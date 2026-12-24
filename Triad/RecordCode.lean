-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.Predict
-- Use ternary levels directly after 6 message coordinates.

namespace Barrier.Ledger
noncomputable section
open scoped Classical
abbrev Stream := ℕ → Digit
end
end Barrier.Ledger

namespace Barrier.Lift.Wiring
noncomputable section
open Ledger

def short (x : Stream) (n : ℕ) := ∀ k, n≤k → x k=0

def trits (x : ℕ) : Stream := fun i => ↑(x/3^i)

theorem fits {x n : ℕ} (h : x<3^n) : short (trits x) n := by
  intro i t
  have l := h.trans_le (Nat.pow_le_pow_right (by decide : 0<3) t)
  rw [trits,Nat.div_eq_of_lt l,Nat.cast_zero]

@[simp] theorem trits_zero : trits 0=0 := by funext i;simp [trits]

theorem chunks_unique {a x y n : ℕ} (lx : x<a^n) (ly : y<a^n)
    (e : ∀ i, x/a^i%a=y/a^i%a) : x=y := by
  induction n generalizing x y
  · simp only [pow_zero] at lx ly;omega
  · rename_i n ih
    have eq : x%a=y%a := by simpa using e 0
    rw [pow_succ'] at lx ly
    have d := ih (x:=x/a) (y:=y/a) (Nat.div_lt_of_lt_mul lx) (Nat.div_lt_of_lt_mul ly)
      (by intro i;rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,←pow_succ'];exact e _)
    rw [← Nat.mod_add_div x a,← Nat.mod_add_div y a,eq,d]

theorem trits_inj : Function.Injective trits := by
  intro x y e
  have b : x+y<2^(x+y) := Nat.lt_two_pow_self
  have t := b.trans_le (Nat.pow_le_pow_left (by decide : 2≤3) (x+y))
  apply chunks_unique (a:=3) (n:=x+y) (by omega) (by omega)
  intro i
  have r := congrArg ZMod.val (congrFun e i)
  simpa only [trits,ZMod.val_natCast] using r


theorem level_digits (j : ℕ) : j+5 < 3^(j/16+3) := by
  have a (k : ℕ) : 16*k+20 < 3^(k+3) := by
    induction k
    · decide
    rename_i k ih
    rw [show k+1+3=k+3+1 by omega,pow_succ]
    omega
  have := a (j/16)
  omega

end
end Barrier.Lift.Wiring

namespace Barrier.Ledger
noncomputable section
open scoped Classical
open Barrier.Lift.Wiring

abbrev Coordinate := Bool × Fin 3
def place (a : Coordinate) := 3*a.1.toNat + a.2.val

theorem limit (a : Coordinate) : place a < 6 := by
  obtain ⟨b,i⟩ := a
  cases b <;> simp only [place,Bool.toNat_false,Bool.toNat_true] <;> omega

theorem distinct : Function.Injective place := by
  rintro ⟨b,i⟩ ⟨d,j⟩ h
  cases b <;> cases d <;> simp only [place,Bool.toNat_false,Bool.toNat_true] at h <;> simp <;> omega

def flatten (m : Message) (a : Coordinate) : Digit :=
  if a.2.val=0 then (m a.1).1 else if a.2.val=1 then (m a.1).2.1 else (m a.1).2.2

def body (m : Message) : Stream := fun n =>
  if h : ∃ a, place a=n then flatten m (Classical.choose h) else 0

theorem at_place (m : Message) (a : Coordinate) : body m (place a) = flatten m a := by
  unfold body
  have h : ∃ u, place u=place a := ⟨_,rfl⟩
  rw [dite_eq_left h,distinct (Classical.choose_spec h)]

theorem body_eq {m r : Message} (eq : body m = body r) : m = r := by
  have h (a : Coordinate) : flatten m a = flatten r a := by
    rw [← at_place,eq,at_place]
  funext b
  exact Prod.ext (h (b,0)) (Prod.ext (h (b,1)) (h (b,2)))

structure Note where
  level : ℕ
  value : Message

abbrev Record := Option Note

def code : Record → Stream
  | none => 0
  | some p => fun k => if k < 6 then body p.value k else trits (p.level+1) (k-6)

theorem tail (p : Note) (j : ℕ) : code (some p) (6+j) = trits (p.level+1) j := by
  simp only [code,ite_eq_right (by omega : ¬6+j<6),Nat.add_sub_cancel_left]

theorem support (p : Note) {i j : ℕ} (a : p.level≤j+4) (l : j/16+9 ≤ i) :
    code (some p) i = 0 := by
  simp only [code,ite_eq_right (by omega : ¬i<6)]
  exact fits (lt_of_le_of_lt (by omega : p.level+1≤j+5) (level_digits j)) _ (by omega)

theorem nonzero (p : Note) : code (some p)≠0 := by
  intro e
  have t : trits (p.level+1)=trits 0 := by
    funext j
    rw [←tail,e,trits_zero]
    rfl
  have h := trits_inj t
  omega

theorem code_injective : Function.Injective code := by
  intro a b e
  cases a
  · cases b
    · rfl
    rename_i p
    exact (nonzero p e.symm).elim
  rename_i p
  cases b
  · exact (nonzero p e).elim
  rename_i q
  have t : trits (p.level+1)=trits (q.level+1) := by
    funext j
    rw [←tail,←tail,e]
  have z : p.level=q.level := by have := trits_inj t; omega
  have w : p.value=q.value := by
    apply body_eq
    funext i
    by_cases h : i<6
    · simpa only [code,ite_eq_left h] using congrFun e i
    have u : ¬ ∃ a : Coordinate, place a=i := by
      rintro ⟨a,rfl⟩
      exact h (limit _)
    simp only [body,dite_eq_right u]
  cases p
  cases q
  congr

end
end Barrier.Ledger
