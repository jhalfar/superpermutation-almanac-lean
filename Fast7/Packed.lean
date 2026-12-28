import Fast7.Turn

namespace SuperpermLowerBounds.Seven.Ports.Packed
open Diagram

structure Row where
  keys : Reach
  ends : Reach

structure Arc where
  row : Row
  shift : Bool
  back : Bool

def row (ci nxt : Nat → Nat) (d : Nat) : Row :=
  ⟨shape ci nxt d, shape id nxt d⟩

def moves (ci nxt : Nat → Nat) (xs : Nat → List Nat) (q : Nat) : List Arc :=
  (xs q).map fun d =>
    ⟨row ci nxt d, ci d == ci (nxt q), ci q == (shape ci nxt d).c5⟩

@[inline] def mask (a : Arc) (js : Bool) (prev e m : Nat) : Nat :=
  let b := if js && a.shift then m % 2 else m
  if e == 0 && prev ≤ 4 && a.back then
    if prev == 0 then 0 else b &&& 55
  else b

@[inline] def step (fn : Nat → Nat → ByteArray → ByteArray)
    (tail : Nat → ByteArray → ByteArray) (h c d m : Nat) (B : ByteArray) :=
  if m == 0 then B
  else if B.get! c != 0 then B
  else
    let B1 := if m % 2 == 1 then fn h d (B.set! c 1) else B.set! c 1
    if B1.size == 0 then B1
    else (tail (m/2) B1).set! c 0

@[inline] def trace (r : Row) (fn : Nat → Nat → ByteArray → ByteArray)
    (m : Nat) (B : ByteArray) : ByteArray :=
  if permit r.keys B m then
    let t0 := step fn (fun _ b => b) 0 r.keys.c5 r.ends.c5
    let t1 := step fn t0 1 r.keys.c4 r.ends.c4
    let t2 := step fn t1 2 r.keys.c3 r.ends.c3
    let t3 := step fn t2 3 r.keys.c2 r.ends.c2
    let t4 := step fn t3 4 r.keys.c1 r.ends.c1
    let t5 := step fn t4 5 r.keys.c0 r.ends.c0
    t5 m B
  else B

@[specialize] def sweep (js : Bool) (prev e m : Nat)
    (fn : Nat → Nat → ByteArray → ByteArray) : List Arc → ByteArray → ByteArray
  | [], B => B
  | a :: xs, B =>
    let C := trace a.row fn (mask a js prev e m) B; if C.size == 0 then C else sweep js prev e m fn xs C

@[specialize] def loop (light heavy : Nat → List Arc)
    (code : Array Line) (js : Bool) (fg nt tp : Nat) :
    Nat → Nat → Nat → Nat → ByteArray → ByteArray
  | 0, _, _, _, _ => ByteArray.empty
  | fuel + 1, i, q, prev, B =>
    let l := code[i]!
    if l.bad then ByteArray.empty
    else if fuel != fg || (q + 8192 * l.d) % nt == tp then
      let a := screen prev l.left
      let u := l.right
      let B1 := if a.mask != 0 then sweep js prev 0 a.mask
        (fun h e B' => loop light heavy code js fg nt tp fuel a.dest[h]! e h B') (light q) B else B
      if B1.size == 0 then B1
      else if u.mask != 0 then sweep js prev 1 u.mask
        (fun h e B' => loop light heavy code js fg nt tp fuel u.dest[h]! e h B') (heavy q) B1 else B1
    else B

@[noinline] def fillMap (n : Nat) (f : Nat → List Arc) : Array (List Arc) :=
  Array.ofFn (n:=n) fun i => f i.val

@[inline] def lookupMap (n : Nat) (f : Nat → List Arc) : Nat → List Arc :=
  let T := fillMap n f
  fun i => if h : i < T.size then T[i] else f i

theorem lookup_eq (n : Nat) (f : Nat → List Arc) : lookupMap n f = f := by
  funext i
  simp only [lookupMap]
  split
  · simp [fillMap]
  rfl

end SuperpermLowerBounds.Seven.Ports.Packed
