import Seven.Dominant
import Seven.Flat
import Std.Data.HashMap.Basic

/-! A finite diagram for a row search. Its builder will be entirely
outside the soundness argument. Only the local tests and the geometric
search have to be checked. -/

namespace SuperpermLowerBounds.Seven.Diagram

structure Label where
  t : Nat
  r : Nat
  d : Nat
  z : Int
deriving BEq, Hashable, Inhabited, Repr

structure Action where
  mask : Nat
  dest : Array Nat
deriving Inhabited, Repr

structure Line where
  bad : Bool
  d : Nat
  left : Action
  right : Action
deriving Inhabited, Repr

@[inline] def Line.act (l : Line) (e : Nat) := if e = 0 then l.left else l.right

structure Machine where
  tags : Array Label
  code : Array Line

structure Model where
  raw : Nat → Nat → Nat → Nat
  light : Nat → Nat → Nat → Int
  heavy : Nat → Nat → Nat → Int
  threshold : Nat → Nat → Nat → Int

def Model.num (U : Model) (p : Label) := U.raw p.t p.r p.d

def Model.step (U : Model) (p : Label) (e : Nat) :=
  combine p.z (pick U.light U.heavy e p.t p.r p.d)

def Model.can (U : Model) (p : Label) (e : Nat) : Bool :=
  (U.num p == 4 || U.num p == 2+e) && decide (min 0 (U.threshold p.t p.r p.d) ≤ U.step p e)

def Model.child (U : Model) (p : Label) (e h : Nat) : Label :=
  ⟨p.t+e, p.r+1, p.d+h, U.step p e⟩

def Model.live (U : Model) (p : Label) : Bool :=
  U.num p == 1 || U.can p 0 || U.can p 1

def initial (h : Nat) : Label := ⟨0,1,h,0⟩

def covers (x y : Label) : Bool :=
  x.t == y.t && x.r == y.r && x.d == y.d && decide (y.z ≤ x.z)

def Machine.coversAt (G : Machine) (i : Nat) (p : Label) : Bool :=
  decide (i < G.code.size) && decide (i < G.tags.size) && covers G.tags[i]! p

def localTest (G : Machine) (U : Model) (kb : Nat) (p : Label) (e : Nat) (a : Action) : Bool :=
  !U.can p e || (List.range kb).all fun j =>
    let h := kb - 1 - j
    let y := U.child p e h
    !U.live y || ((a.mask / 2^j) % 2 == 1 && decide (h < a.dest.size) &&
      G.coversAt a.dest[h]! y)

def entryTest (G : Machine) (U : Model) (kb : Nat) (i : Nat) : Bool :=
  let p := G.tags[i]!
  let l := G.code[i]!
  l.d == p.d && (l.bad || (U.num p != 1 &&
    localTest G U kb p 0 l.left && localTest G U kb p 1 l.right))

/-- Decreasing check on an array, without allocating a list of positions. -/
def checkAll (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && checkAll f n

def valid (G : Machine) (U : Model) (kb : Nat) : Bool :=
  G.tags.size == G.code.size &&
    (List.range kb).all (fun h => G.coversAt h (initial h)) &&
    checkAll (entryTest G U kb) G.code.size

def plan (U : RuleBook) : Model :=
  ⟨KS.codeT U.A U.R U.W U.code,
   lookup U.A (U.R+1) U.W U.t₀ U.f₀, lookup U.A (U.R+1) U.W U.t₁ U.f₁,
   lookup U.A (U.R+1) U.W U.limit U.threshold⟩

/- Untrusted builder. Bucket sizes greater than one can round a tag
upwards. The validator deals with all such cases by monotonicity. -/
structure Queue where
  tags : Array Label := #[]
  ids : Std.HashMap Label Nat := {}
  data : Array Line := #[]

def Queue.intern (b : Queue) (p : Label) : Nat × Queue :=
  match b.ids[p]? with
  | some i => (i,b)
  | none => (b.tags.size,{ b with tags := b.tags.push p, ids := b.ids.insert p b.tags.size })

def coarsen (q : Nat) (p : Label) : Label :=
  if p.z > 80 then {p with z := max 1000000 p.z} else
  if q ≤ 1 then p else { p with z := -((-p.z:Int)/q)*q }

def extend (U : Model) (kb q : Nat) (p : Label) (e : Nat) (b : Queue) : Action × Queue := Id.run do
  if !U.can p e then return (⟨0,#[]⟩,b)
  let mut mk := 0
  let mut dst := #[]
  let mut queue := b
  for h in [:kb] do
    let y := U.child p e h
    if U.live y then
      let (i,a) := queue.intern (coarsen q y)
      mk := mk + 2^(kb-1-h)
      dst := dst.push i
      queue := a
    else
      dst := dst.push 0
  return (⟨mk,dst⟩,queue)

def build (U : Model) (kb q cap : Nat) : Machine := Id.run do
  let mut b : Queue := {}
  for h in [:kb] do
    b := (b.intern (initial h)).2
  for i in [:cap] do
    if i ≥ b.tags.size then break
    let p := b.tags[i]!
    if p.r ≥ 150 || U.num p == 1 then
      b := {b with data := b.data.push ⟨true,p.d,default,default⟩}
    else
      let (a,b₁) := extend U kb q p 0 b
      let (a',b₂) := extend U kb q p 1 b₁
      b := {b₂ with data := b₂.data.push ⟨false,p.d,a,a'⟩}
  return ⟨b.tags,b.data⟩

/-- Follow just the geometric walk. Values of the arithmetic cuts have
already been folded into the diagram. -/
@[specialize] def walk (ci nxt : Nat → Nat) (s3 s4 : Nat → List Nat) (kb : Nat)
    (code : Array Line) (js : Bool) (fg nt tp : Nat) :
    Nat → Nat → Nat → ByteArray → ByteArray
  | 0, _, _, _ => ByteArray.empty
  | fuel + 1, i, q, B =>
    let l := code[i]!
    if l.bad then ByteArray.empty
    else if fuel != fg || (q + 8192 * l.d) % nt == tp then
      let cq := ci (nxt q)
      let a := l.left
      let a' := l.right
      let B1 :=
        if a.mask != 0 then
          PS.all (fun D B' => KS.walkG ci nxt
            (fun h e B'' => walk ci nxt s3 s4 kb code js fg nt tp fuel a.dest[h]! e B'')
            kb (K16.jsM js ci cq D a.mask) D B') (s3 q) B
        else B
      if B1.size == 0 then B1
      else if a'.mask != 0 then
        PS.all (fun D B' => KS.walkG ci nxt
          (fun h e B'' => walk ci nxt s3 s4 kb code js fg nt tp fuel a'.dest[h]! e B'')
          kb (K16.jsM js ci cq D a'.mask) D B') (s4 q) B1
      else B1
    else B

@[specialize] def part (ci nxt : Nat → Nat) (s3 s4 : Nat → List Nat) (st kb : Nat)
    (code : Array Line) (js : Bool) (sz fuel fg nt tp : Nat) : Bool :=
  (PS.walk ci nxt (fun h e B => walk ci nxt s3 s4 kb code js fg nt tp fuel h e B)
    kb st (PS.marks0 sz)).size == 0

@[noinline] def run (k : Nat) (code : Array Line) (js : Bool) (fuel ds nt pa pb : Nat) : Bool :=
  let jl := PS.permCodes k k
  let ciT := PS.ciTab k jl
  let nxtT := PS.nxtTab k jl
  let s3T := PS.sdTab k 3 jl
  let s4T := PS.sdTab k 4 jl
  KS.par (fun tp => part (fun i => ciT[i]!) (fun i => nxtT[i]!) (fun i => s3T[i]!)
    (fun i => s4T[i]!) (jl.idxOf (PS.idcF k)) (k-1) code
    js jl.length fuel (fuel-ds) nt tp) pa pb

def execute (C : Scale) (k : Nat) (caps : List (List Nat)) (s lo hi : Nat) (js : Bool)
    (q cap fuel ds nt pa pb : Nat) : Bool :=
  let U := plan (book C k caps s lo hi)
  let G := build U (k-1) q cap
  if valid G U (k-1) then run k G.code js fuel ds nt pa pb else true

end SuperpermLowerBounds.Seven.Diagram
