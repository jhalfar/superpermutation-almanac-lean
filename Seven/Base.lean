import LowerBounds.K16Search

/-! Arithmetic front end for Jakub Halfar's K16Search (L-0027).
This module imports only the original executable definitions. -/

namespace SuperpermLowerBounds.Seven

open KS (minLe tabA tab2 look2 potN potS cutF codeF)

def pick (fN fS : Nat → Nat → Nat → Int) (kd : Nat) := if kd = 0 then fN else fS

structure Scale where
  a : Nat
  b : Nat
  h : Nat
  change : Int → Int
  inc : ∀ {i j : Int}, i ≤ j → change i ≤ change j
  zero : change 0 = 0

def rank (C : Scale) (x y : Int) := x + C.change y

/-- A signed value carries both extrema of a comparison. The cut may
supply an opposite witness only if its lower bound is at most its own score. -/
def signed (own other : Int) := if other ≤ own then max 0 (-other) else min 0 own

structure Task where
  P : Nat → Nat → Nat
  s : Nat
  lo : Nat
  hi : Nat

structure Bounds where
  prev : Nat → Nat → Nat → Int
  next : Nat → Nat → Nat → Int

variable (C : Scale) (J : Task) (D : Bounds)

def core (e t r d : Nat) := pick (potN C.a C.b C.h) (potS C.a C.b C.h) e t r d

def wtNeg (e t d : Nat) := pick (potN 0 1 3) (potS 0 1 3) e t 0 d

def own (e t r d : Nat) : Int := rank C (core C e t r d) (wtNeg e t d)

def projected (e t d x : Nat) : Int :=
  rank C (potN C.a C.b C.h J.s (J.P J.s x + 1) x - core C e t 0 d)
         (potN 0 1 3 J.s 0 x - wtNeg e t d)

def f (e t r d : Nat) : Int := signed (own C e t r d) (D.prev e t d - (C.a:Int)*r)

def allow := cutF (fun _ _ _ => 0) D.next

def previous (C : Scale) (J : Task) (e t d : Nat) :=
  minLe (fun x => decide (J.lo ≤ x) && decide (d ≤ x)) (projected C J e t d) 10000000 J.hi

def possible (J : Task) (t r d v y : Nat) :=
  min (J.P v y) (r + max (J.P (v-t) (y-d)) (J.P (v-t-1) (y-d)))

def future (C : Scale) (J : Task) (past : Nat → Nat → Int) (t r d : Nat) :=
  minLe (fun v => decide (t ≤ v))
    (fun v => minLe (fun y => decide (d ≤ y))
      (fun y => past v y - (C.a:Int)*possible J t r d v y) 0 J.hi) 0 J.s

def tables (C : Scale) (J : Task) : Bounds :=
  ⟨previous C J, future C J (previous C J 0)⟩

@[inline] def lookup {α : Type} [Inhabited α] (A B W : Nat) (T : Array α)
    (fn : Nat → Nat → Nat → α) (t r d : Nat) :=
  if t < A && r < B && d < W then T[(t*B+r)*W+d]! else fn t r d

def cached (C : Scale) (J : Task) : Bounds :=
  let cache := tabA 2 (J.s+1) (J.hi+1) (previous C J)
  let prev := lookup 2 (J.s+1) (J.hi+1) cache (previous C J)
  ⟨prev,future C J (prev 0)⟩

def angle (w : Int) : Int :=
  if w ≤ 24 then 0
  else if w ≤ 36 then 72 - 3*w
  else if w ≤ 48 then 18 - (3*w+1)/2
  else if w ≤ 60 then 3*w/2 - 126
  else if w ≤ 72 then 2*w - 156
  else if w ≤ 84 then w - 84
  else 0

def compare (y : Int) := 12*y + angle (-y)

end SuperpermLowerBounds.Seven
