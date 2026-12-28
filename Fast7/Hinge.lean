import Fast7.Packed

/- Full rows with equal possible next entries can share one recursive call.
   A tag above one reserves one side of such a choice. On visiting a
   reserved class, activate the other side. The tag is restored on return.
   The loop and the scan follow Fast7.Reference (Jakub Halfar, Apache 2.0). -/
namespace SuperpermLowerBounds.Seven.Ports.Hinge
open Diagram Packed

def outLight (ci nxt : Nat → Nat) (s3 : Nat → List Nat) (q : Nat) : List Nat :=
  let v := shape ci nxt q
  let used := [v.c0,v.c1,v.c2,v.c3,v.c4,v.c5]
  (s3 q).filter fun d => !(used.contains (ci d)) && ci q != (shape ci nxt d).c5

def fullEnds (ci nxt : Nat → Nat) (s3 s4 : Nat → List Nat) (q : Nat) :=
  (outLight ci nxt s3 q, s4 q)

abbrev Posts := Nat → List Nat × List Nat

def same (posts : Posts) (x y : Arc) : Bool :=
  x.row.keys.c0 == y.row.keys.c5 && x.row.keys.c5 == y.row.keys.c0 &&
  posts x.row.ends.c5 == posts y.row.ends.c5

inductive Group where
  | one (x : Arc)
  | two (x y : Arc)

def groups (posts : Posts) : List Arc → List Group
  | [] => []
  | [x] => [.one x]
  | x :: y :: xs =>
    if same posts x y then .two x y :: groups posts xs
    else .one x :: .one y :: groups posts xs

def plain (ci nxt : Nat → Nat) (xs : List Nat) :=
  xs.map fun d => Group.one ⟨row ci nxt d,false,false⟩

def ready (ci nxt : Nat → Nat) (s3 s4 : Nat → List Nat) (e q : Nat) (prev : Nat) : List Group :=
  if prev == 0 then
    let p := fullEnds ci nxt s3 s4 q
    plain ci nxt (if e == 0 then p.1 else p.2)
  else
    groups (fullEnds ci nxt s3 s4) (moves ci nxt (if e == 0 then s3 else s4) q)

@[noinline] def fillGroups (n : Nat) (f : Nat → Nat → List Group) :=
  Array.ofFn (n:=n) fun i => (f i.val 0, f i.val 1)

@[inline] def lookupGroups (n : Nat) (f : Nat → Nat → List Group) : Nat → Nat → List Group :=
  let m := fillGroups n f
  fun q p => if h : q < m.size then
    if p == 0 then m[q].1 else m[q].2
  else f q p

abbrev Call := Nat → Nat → Nat → Nat → ByteArray → ByteArray

@[inline] def busy (occ : Nat) (v : UInt8) :=
  v != 0 && (v == 1 || occ.testBit v.toNat)

@[inline] def activate (occ : Nat) (v : UInt8) :=
  if v == 0 then occ else occ ||| (1 <<< (v.toNat ^^^ 1))

@[inline] def point (fn : Call) (top : Nat)
    (tail : Nat → Nat → ByteArray → ByteArray) (h c d m occ : Nat) (B : ByteArray) :=
  if m == 0 then B
  else
    let tag := B.get! c
    if busy occ tag then B
    else
      let state := activate occ tag
      let B1 := if m % 2 == 1 then fn h d top state (B.set! c 1) else B.set! c 1
      if B1.size == 0 then B1
      else (tail (m/2) state B1).set! c tag

@[inline] def lightScan (r : Reach) (B : ByteArray) (m : Nat) : Bool :=
  if m == 0 then false else if B.get! r.c0 == 1 then false else
  if m % 2 == 1 then true else let m := m / 2
  if m == 0 then false else if B.get! r.c1 == 1 then false else
  if m % 2 == 1 then true else let m := m / 2
  if m == 0 then false else if B.get! r.c2 == 1 then false else
  if m % 2 == 1 then true else let m := m / 2
  if m == 0 then false else if B.get! r.c3 == 1 then false else
  if m % 2 == 1 then true else let m := m / 2
  if m == 0 then false else if B.get! r.c4 == 1 then false else
  if m % 2 == 1 then true else let m := m / 2
  if m == 0 then false else if B.get! r.c5 == 1 then false else m % 2 == 1

@[inline] def strip (r : Row) (fn : Call) (top occ m : Nat) (B : ByteArray) : ByteArray :=
  if lightScan r.keys B m then
    let t0 := point fn top (fun _ _ b => b) 0 r.keys.c5 r.ends.c5
    let t1 := point fn top t0 1 r.keys.c4 r.ends.c4
    let t2 := point fn top t1 2 r.keys.c3 r.ends.c3
    let t3 := point fn top t2 3 r.keys.c2 r.ends.c2
    let t4 := point fn top t3 4 r.keys.c1 r.ends.c1
    let t5 := point fn top t4 5 r.keys.c0 r.ends.c0
    t5 m occ B
  else B

@[inline] def paint (k : Reach) (u v : UInt8) (B : ByteArray) :=
  (((((B.set! k.c0 u).set! k.c1 v).set! k.c2 v).set! k.c3 v).set! k.c4 v).set! k.c5 u

@[inline] def coupled (x y : Row) (fn : Call) (top occ : Nat) (B : ByteArray) :=
  let a := paint x.keys 1 top.toUInt8 B
  let b := paint y.keys 1 (top+1).toUInt8 a
  let z := fn 0 x.ends.c5 (top+2) occ b
  if z.size == 0 then z else paint x.keys 0 0 (paint y.keys 0 0 z)

@[inline] def visitPair (wide : Bool) (x y : Row) (fn : Call) (top occ m n : Nat)
    (B : ByteArray) :=
  if wide && top < 62 && m.testBit 5 && n.testBit 5 && full x.keys B && full y.keys B then
    let Z := coupled x y fn top occ B
    if Z.size == 0 then Z
    else
      let A := strip x fn top occ (m%32) Z
      if A.size == 0 then A else strip y fn top occ (n%32) A
  else
    let A := strip x fn top occ m B
    if A.size == 0 then A else strip y fn top occ n A

@[specialize] def sweep (js wide : Bool) (prev e m top occ : @& Nat) (fn : Call) :
    @& List Group → ByteArray → ByteArray
  | [], B => B
  | g :: gs, B =>
    let Z := match g with
      | .one x => strip x.row fn top occ (mask x js prev e m) B
      | .two x y => visitPair wide x.row y.row fn top occ
          (mask x js prev e m) (mask y js prev e m) B
    if Z.size == 0 then Z else sweep js wide prev e m top occ fn gs Z

@[specialize] def loop (light heavy : Nat → Nat → List Group)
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
      let B1 := if a.mask != 0 then sweep js wide prev 0 a.mask top occ
        (fun h e t z B' => loop light heavy code js fg nt tp fuel a.dest[h]! e h t z B')
        (light q prev) B else B
      if B1.size == 0 then B1
      else if u.mask != 0 then sweep js wide prev 1 u.mask top occ
        (fun h e t z B' => loop light heavy code js fg nt tp fuel u.dest[h]! e h t z B')
        (heavy q prev) B1 else B1
    else B

@[specialize] def unit (ci nxt : Nat → Nat) (light heavy : Nat → Nat → List Group)
    (st : Nat) (code : Array Line) (js : Bool) (sz fuel fg nt tp : Nat) : Bool :=
  (PS.walk ci nxt (fun h e B => loop light heavy code js fg nt tp fuel h e h 2 0 B)
    6 st (PS.marks0 sz)).size == 0

@[noinline] def launch (code : Array Line) (js : Bool) (fuel ds nt pa pb : Nat) : Bool :=
  let jl := PS.permCodes 7 7
  let ciT := PS.ciTab 7 jl
  let nxtT := PS.nxtTab 7 jl
  let s3T := PS.sdTab 7 3 jl
  let s4T := PS.sdTab 7 4 jl
  let ci := fun i : Nat => ciT[i]!
  let nxt := fun i : Nat => nxtT[i]!
  let get := ready ci nxt (fun i => s3T[i]!) (fun i => s4T[i]!)
  let light := lookupGroups jl.length (get 0)
  let heavy := lookupGroups jl.length (get 1)
  KS.par (fun tp => unit ci nxt light heavy
    (jl.idxOf (PS.idcF 7)) code js jl.length fuel (fuel-ds) nt tp) pa pb

def paired (C : Scale) (caps : List (List Nat)) (s lo hi : Nat) (js : Bool)
    (q cap fuel ds nt pa pb : Nat) : Bool :=
  let U := plan (book C 7 caps s lo hi)
  let G := build U 6 q cap
  if valid G U 6 then launch G.code js fuel ds nt pa pb else true

end SuperpermLowerBounds.Seven.Ports.Hinge
