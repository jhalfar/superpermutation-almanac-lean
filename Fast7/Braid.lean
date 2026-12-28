import Fast7.Train
import Fast7.Hinge

/- A paid move is screened against the single-row cuts on both sides.
   The two groups separate those allowing a four or a six on the right
   from those allowing only a shorter row or a five. -/
namespace SuperpermLowerBounds.Seven.Ports.Braid
open Diagram Packed Hinge

def ordinary (x y : Nat) : Bool :=
  PS.ovlF (16 ^ (7-1) - 1) (16 ^ (7-3)) (16 ^ 3) x y

def mode (prev : Nat) : Nat :=
  if prev == 0 || prev == 2 then 0 else if prev ≤ 4 then 3 else 5

def shiftOne (x : Nat) : Nat := x % 16^6 * 16 + x / 16^6

def shiftSix (x : Nat) : Nat := x % 16 * 16^6 + x / 16

def takeStart (key nxt : Nat → Nat) (k q v : Nat) : Bool :=
  !(k == 0 && ordinary (key (nxt q)) (key v)) &&
    !(k ≤ 4 && ordinary (shiftOne (key q)) (key v))

def label (d : Nat) (last single : Bool) : Nat :=
  4*d + (if last then 2 else 0) + (if single then 1 else 0)

def token (key nxt : Nat → Nat) (q v : Nat) : Nat :=
  label v (ordinary (key q) (key (shape id nxt v).c5))
    (ordinary (key q) (shiftSix (key v)))

def starts (key nxt : Nat → Nat) (s4 : Nat → List Nat) (k q : Nat) : List Nat :=
  ((s4 q).filter (takeStart key nxt k q)).map (token key nxt q)

structure Pack where
  any : List Group
  short : List Group

def order (ci nxt : Nat → Nat) (p : Posts) (xs : List Nat) : Pack :=
  let large := xs.filter (fun d => d%4 == 0)
  let small := xs.filter (fun d => d%4 != 0)
  ⟨groups p (large.map fun d => ⟨row ci nxt (d/4),false,false⟩),
   small.map fun d => Group.one ⟨row ci nxt (d/4),d%2 == 1,false⟩⟩

def actions (ci nxt key : Nat → Nat) (s3 s4 : Nat → List Nat) (q k : Nat) : Pack :=
  let p := fullEnds ci nxt s3 (starts key nxt s4 0)
  order ci nxt p (starts key nxt s4 k q)

structure Plans where
  long : Pack
  split : Pack
  raw : Pack

@[noinline] def fillPlans (n : Nat) (f : Nat → Nat → Pack) : Array Plans :=
  Array.ofFn (n:=n) fun i => ⟨f i.val 0, f i.val 3, f i.val 5⟩

@[inline] def selectPlans (n : Nat) (f : Nat → Nat → Pack) : Nat → Nat → Pack :=
  let t := fillPlans n f
  fun q p => if h : q < t.size then
    if p == 0 || p == 2 then t[q].long else if p ≤ 4 then t[q].split else t[q].raw
  else f q (mode p)

@[inline] def paid (js wide : Bool) (prev m top occ : Nat) (fn : Call)
    (arcs : @& Pack) (B : ByteArray) : ByteArray :=
  let X := Hinge.sweep js wide prev 1 m top occ fn arcs.any B
  if X.size == 0 then X else
    let little := m &&& 23
    if little != 0 then Hinge.sweep js wide prev 1 little top occ fn arcs.short X else X

@[specialize] def loop (light : Nat → Nat → List Group) (heavy : Nat → Nat → Pack)
    (code : @& Array Line) (js : Bool) (fg nt tp : @& Nat) :
    @& Nat → @& Nat → @& Nat → @& Nat → @& Nat → @& Nat → ByteArray → ByteArray
  | 0, _, _, _, _, _, _ => ByteArray.empty
  | fuel + 1, i, q, prev, top, occ, B =>
    let l := code[i]!
    if l.bad then ByteArray.empty
    else if fuel != fg || (q + 8192 * l.d) % nt == tp then
      let a := screen prev l.left
      let u := l.right
      let wide := fuel != fg+1
      let B1 := if a.mask != 0 then Hinge.sweep js wide prev 0 a.mask top occ
        (fun h e t z B' => loop light heavy code js fg nt tp fuel a.dest[h]! e h t z B')
        (light q prev) B else B
      if B1.size == 0 then B1
      else if u.mask != 0 then paid js wide prev u.mask top occ
        (fun h e t z B' => loop light heavy code js fg nt tp fuel u.dest[h]! e h t z B')
        (heavy q prev) B1 else B1
    else B

@[specialize] def unit (ci nxt : Nat → Nat) (light : Nat → Nat → List Group)
    (heavy : Nat → Nat → Pack)
    (st : Nat) (code : Array Line) (js : Bool) (sz fuel fg nt tp : Nat) : Bool :=
  (PS.walk ci nxt (fun h e B => loop light heavy code js fg nt tp fuel h e h 2 0 B)
    6 st (PS.marks0 sz)).size == 0

@[noinline] def launch (code : Array Line) (js : Bool) (fuel ds nt pa pb : Nat) : Bool :=
  let jl := PS.permCodes 7 7
  let keys := jl.toArray
  let ciT := PS.ciTab 7 jl
  let nxtT := PS.nxtTab 7 jl
  let s3T := PS.sdTab 7 3 jl
  let s4T := PS.sdTab 7 4 jl
  let ci := fun i : Nat => ciT[i]!
  let nxt := fun i : Nat => nxtT[i]!
  let key := fun i : Nat => keys[i]!
  let s3 := fun i : Nat => s3T[i]!
  let s4 := fun i : Nat => s4T[i]!
  let light := lookupGroups jl.length (Hinge.ready ci nxt s3 (starts key nxt s4 0) 0)
  let heavy := selectPlans jl.length (actions ci nxt key s3 s4)
  KS.par (fun tp => unit ci nxt light heavy
    (jl.idxOf (PS.idcF 7)) code js jl.length fuel (fuel-ds) nt tp) pa pb

end SuperpermLowerBounds.Seven.Ports.Braid
