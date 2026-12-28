import Fast7.Trim

/-! A fixed six-entry lookahead for Seven.Diagram.
The geometry table is shared by all parallel parts. The executable
test is proved equal to the variable-length traversal with screen. -/

namespace SuperpermLowerBounds.Seven.Ports
open Diagram

@[inline] def more (ci nxt : Nat → Nat) (B : ByteArray)
    (tail : Nat → Nat → Bool) (mk D : Nat) : Bool :=
  if mk == 0 then false
  else if B.get! (ci D) != 0 then false
  else if mk % 2 == 1 then true
  else tail (mk / 2) (nxt D)

@[inline] def scan6 (ci nxt : Nat → Nat) (B : ByteArray) (mk D : Nat) :=
  let step := more ci nxt B
  step (step (step (step (step (step (fun _ _ => false)))))) mk D

theorem scan6_ok (ci nxt : Nat → Nat) (B : ByteArray) (mk D : Nat) :
    scan6 ci nxt B mk D = KS.scanLive ci nxt B 6 mk D := by
  simp only [scan6,more,KS.scanLive]

structure Reach where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  c5 : Nat
deriving Inhabited

def shape (ci nxt : Nat → Nat) (q : Nat) : Reach :=
  ⟨ci q, ci (nxt q), ci (nxt (nxt q)), ci (nxt (nxt (nxt q))), ci (nxt (nxt (nxt (nxt q)))), ci (nxt (nxt (nxt (nxt (nxt q)))))⟩

@[inline] def full (r : Reach) (B : ByteArray) : Bool :=
  if B.get! r.c0 != 0 then false
  else if B.get! r.c1 != 0 then false
  else if B.get! r.c2 != 0 then false
  else if B.get! r.c3 != 0 then false
  else if B.get! r.c4 != 0 then false
  else if B.get! r.c5 != 0 then false
  else true

@[inline] def permit (r : Reach) (B : ByteArray) (m : Nat) : Bool :=
  if m == 32 then full r B else
  if m == 0 then false else if B.get! r.c0 != 0 then false else
  if m % 2 == 1 then true else let m := m / 2
  if m == 0 then false else if B.get! r.c1 != 0 then false else
  if m % 2 == 1 then true else let m := m / 2
  if m == 0 then false else if B.get! r.c2 != 0 then false else
  if m % 2 == 1 then true else let m := m / 2
  if m == 0 then false else if B.get! r.c3 != 0 then false else
  if m % 2 == 1 then true else let m := m / 2
  if m == 0 then false else if B.get! r.c4 != 0 then false else
  if m % 2 == 1 then true else let m := m / 2
  if m == 0 then false else if B.get! r.c5 != 0 then false else
  if m % 2 == 1 then true else false

@[inline] def ride (ci nxt : Nat → Nat) (get : Nat → Reach)
    (fn : Nat → Nat → ByteArray → ByteArray) (m D : Nat) (B : ByteArray) :=
  if permit (get D) B m then KS.walkM ci nxt fn 6 m D B else B

@[specialize] def dash (ci nxt : Nat → Nat) (s3 s4 : Nat → List Nat) (get : Nat → Reach)
    (code : Array Line) (js : Bool) (fg nt tp : Nat) :
    Nat → Nat → Nat → Nat → ByteArray → ByteArray
  | 0, _, _, _, _ => ByteArray.empty
  | fuel + 1, i, q, prev, B =>
    let l := code[i]!
    if l.bad then ByteArray.empty
    else if fuel != fg || (q + 8192 * l.d) % nt == tp then
      let cq := ci (nxt q)
      let a := screen prev l.left
      let a' := l.right
      let B1 :=
        if a.mask != 0 then
          PS.all (fun D B' => ride ci nxt get
            (fun h e B'' => dash ci nxt s3 s4 get code js fg nt tp fuel a.dest[h]! e h B'')
            (K16.jsM js ci cq D a.mask) D B') (s3 q) B
        else B
      if B1.size == 0 then B1
      else if a'.mask != 0 then
        PS.all (fun D B' => ride ci nxt get
          (fun h e B'' => dash ci nxt s3 s4 get code js fg nt tp fuel a'.dest[h]! e h B'')
          (K16.jsM js ci cq D a'.mask) D B') (s4 q) B1
      else B1
    else B

@[specialize] def share (ci nxt : Nat → Nat) (s3 s4 : Nat → List Nat) (get : Nat → Reach) (st : Nat)
    (code : Array Line) (js : Bool) (sz fuel fg nt tp : Nat) : Bool :=
  (PS.walk ci nxt (fun h e B => dash ci nxt s3 s4 get code js fg nt tp fuel h e h B)
    6 st (PS.marks0 sz)).size == 0

@[noinline] def fill (n : Nat) (f : Nat → Reach) : Array Reach :=
  Array.ofFn (n:=n) fun i => f i.val

@[inline] def choose (T : Array Reach) (f : Nat → Reach) (i : Nat) : Reach :=
  if h : i < T.size then T[i] else f i

@[noinline] def launch (code : Array Line) (js : Bool) (fuel ds nt pa pb : Nat) : Bool :=
  let jl := PS.permCodes 7 7
  let ciT := PS.ciTab 7 jl
  let nxtT := PS.nxtTab 7 jl
  let s3T := PS.sdTab 7 3 jl
  let s4T := PS.sdTab 7 4 jl
  let ci := fun i : Nat => ciT[i]!
  let nxt := fun i : Nat => nxtT[i]!
  let T := fill jl.length (shape ci nxt)
  let get := choose T (shape ci nxt)
  KS.par (fun tp => share ci nxt (fun i => s3T[i]!) (fun i => s4T[i]!) get
    (jl.idxOf (PS.idcF 7)) code js jl.length fuel (fuel-ds) nt tp) pa pb

def ready (C : Scale) (caps : List (List Nat)) (s lo hi : Nat) (js : Bool)
    (q cap fuel ds nt pa pb : Nat) : Bool :=
  let U := plan (book C 7 caps s lo hi)
  let G := build U 6 q cap
  if valid G U 6 then launch G.code js fuel ds nt pa pb else true

end SuperpermLowerBounds.Seven.Ports
