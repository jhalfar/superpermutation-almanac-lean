import Fast7.Packed

/- Precompute legal starts after a known last class or a full wheel.
   The four lists distinguish a forced length six and a full predecessor.
   This file only defines the checker. -/
namespace SuperpermLowerBounds.Seven.Ports.Toll
open Diagram Packed

def labels (ci nxt : Nat → Nat) (allSix : Bool) (q : Nat) : List Nat :=
  if allSix then
    let r := shape ci nxt q
    [r.c0,r.c1,r.c2,r.c3,r.c4,r.c5]
  else [ci q]

def meet (key : Nat → Nat) (a b : Nat) : Bool :=
  PS.ovlF (16 ^ (7-1) - 1) (16 ^ (7-3)) (16 ^ 3) (key a) (key b)

def keep (omitPaid : Bool) (ci nxt key : Nat → Nat) (e : Nat)
    (source target : Bool) (q d : Nat) : Bool :=
  let a := labels ci nxt source q
  let b := labels ci nxt target d
  let z := (shape id nxt d).c5
  !(a.any (fun x => b.contains x)) &&
    !(e == 0 && source && ci q == ci z) &&
    !(omitPaid && e == 1 && source && meet key (nxt q) d) &&
    !(omitPaid && e == 1 && target && meet key q z)

def available (omitPaid : Bool) (ci nxt key : Nat → Nat) (xs : Nat → List Nat)
    (e : Nat) (source target : Bool) (q : Nat) : List Nat :=
  (xs q).filter (keep omitPaid ci nxt key e source target q)

structure Pool where
  any : List Arc
  into : List Arc
  out : List Arc
  both : List Arc

def assemble (omitPaid : Bool) (ci nxt key : Nat → Nat) (xs : Nat → List Nat)
    (e q : Nat) : Pool :=
  let act := fun x y => moves ci nxt (available omitPaid ci nxt key xs e x y) q
  ⟨act false false,act false true,act true false,act true true⟩

end SuperpermLowerBounds.Seven.Ports.Toll
