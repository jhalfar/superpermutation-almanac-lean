import Sharp.Alignment
import Sharp.Spikes

open Finset CoefficientTwoPrecision.FiniteRoles
open CoefficientTwoPrecision.RobustMatching

namespace TwoErasures

variable {M m k R : ℕ} {β : Type}

def lifts (p : Fin k → Bool) : Vec k := fun i => bit (p i)

theorem mask_small (p : Fin k → Bool) (i) : 0 ≤ lifts p i ∧ lifts p i≤1 := by
  unfold lifts
  cases p i <;> decide

theorem as_meeting {q z : Fin k → ℕ} (F G : Role k ≃ β) (u v : ZMod M) (p t : Fin k → Bool)
    (col : ∀ i j, Matches F G i j →
      (q i:ZMod M)+u+↑(bit (p i))=↑(z j)+v+↑(bit (t j))) :
    Meeting M q z F G (lifts p) (lifts t) (v-u) := by
  refine ⟨mask_small _,mask_small _,?_⟩
  intro i j m
  unfold lifts
  linear_combination col i j m

theorem Shape.separate {q : Fin k → ℕ} (a : Shape M k R q)
    (i j) (e : ℤ) (lo : -4 ≤ e) (hi : e≤4)
    (eq : (q i:ZMod M)-↑(q j)=↑e) : i=j := by
  have zi : (((q i:ℤ)-q j-e:ℤ):ZMod M)=0 := by push_cast; rw [eq,sub_self]
  have bi := a.upper i
  have bj := a.upper j
  have s := a.size
  have := exact_zero zi (by omega) (by omega)
  rcases lt_trichotomy i j with l|l|l
  · have := a.gap _ _ l
    omega
  · exact l
  · have := a.gap _ _ l
    omega

theorem Shape.wide {q : Fin (m+1) → ℕ} (a : Shape M (m+1) R q) :
    Wide (fun i => (q i:ZMod M)) := by
  refine ⟨a.separate,?_⟩
  intro C F G u v p t eq
  obtain ⟨s,h⟩ := (as_meeting F G u v p t eq).unroll a a (by omega)
  exact h.diagonal
#print axioms TwoErasures.Shape.wide
end TwoErasures
