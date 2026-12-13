import Quantitative.RobustMatching
import Quantitative.FiniteRoles
import Mathlib.Tactic

/-! Adapted from Quantitative.Spikes, Jay Pantone, L-0045, 9259a3cb.
The separation assumption is unchanged. Replace the two pins by the
diagonal matching property they imply. The contour statements keep
exactly their original types. -/

namespace CoefficientTwoPrecision.RobustMatching
open FiniteRoles

variable {M : Nat} {A B : Type}

structure Wide (q : A → ZMod M) : Prop where
  separate : ∀ i j, ∀ e : ℤ, -4 ≤ e → e ≤ 4 →
    q i - q j = (e : ZMod M) → i=j
  matching : ∀ {Control : Type} (F G : Option A ≃ Control) (t t' : ZMod M) (p p' : A → Bool),
    (∀ i j, F (some i)=G (some j) →
      q i + t + (bit (p i) : ZMod M) = q j + t' + (bit (p' j) : ZMod M)) →
    ∀ i j, F (some i)=G (some j) → i=j

theorem wide_injective (q : A → ZMod M) (h : Wide q) : Function.Injective q := by
  intro i j ij
  exact h.separate i j 0 (by decide) (by decide) (by simp [ij])

theorem wide_reindex (f : A ≃ B) (q : B → ZMod M) (h : Wide q) :
    Wide (q ∘ f) := by
  refine ⟨fun i j e lo hi eq => f.injective (h.separate _ _ e lo hi eq),?_⟩
  intro C F G t t' p p' eq i j m
  apply f.injective
  apply h.matching (f.symm.optionCongr.trans F) (f.symm.optionCongr.trans G)
    t t' (p ∘ f.symm) (p' ∘ f.symm) _ (f i) (f j)
  · simpa only [Equiv.trans_apply,Equiv.optionCongr_apply,Option.map_some,Equiv.symm_apply_apply] using m
  · intro x y he
    simpa using eq (f.symm x) (f.symm y) (by exact he)

theorem wide_zero [DecidableEq A] {q : A → ZMod M} (h : Wide q)
    (i j : A) (e : ℤ) (lo : -4 ≤ e) (hi : e ≤ 4)
    (eq : difference q (pairIndex i j) = difference q none + (e : ZMod M)) :
    pairIndex i j = none := by
  rw [difference_pairIndex] at eq
  have ne := h.separate i j e lo hi (by simpa [difference] using eq)
  simp [pairIndex,ne]

theorem pin_matches {k : Nat} {Control : Type} (_hk : 3 ≤ k)
    (q : Fin k → ZMod M) (wide : Wide q)
    (first second : Role k ≃ Control) (t t' : ZMod M) (p p' : Fin k → Bool)
    (eq : ∀ i j, Matches first second i j →
      q i + t + (bit (p i) : ZMod M) = q j + t' + (bit (p' j) : ZMod M)) :
    ∀ i j, Matches first second i j → i=j := by
  exact wide.matching first second t t' p p' eq
end CoefficientTwoPrecision.RobustMatching
