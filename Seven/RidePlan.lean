import Seven.JointPlan
import Seven.SeedRideSound
import Seven.ScalarRideSound
import Seven.RimRideSound

namespace SuperpermLowerBounds.Seven.Mixed
open T5901J T5901 PS J16 J15
set_option maxHeartbeats 3200000

def EitherCov (N : ℕ) (old fresh : ℕ → ℕ → Bool) : Prop :=
  ∀ i < N, ∃ l r, l ≤ i ∧ i < r ∧ (old l r = false ∨ fresh l r = false)

theorem EitherCov.ofOld {N : ℕ} {old fresh : ℕ → ℕ → Bool} (h : Cov N old) :
    EitherCov N old fresh := by
  intro i hi
  obtain ⟨l,r,lo,up,hit⟩ := h i hi
  exact ⟨l,r,lo,up,Or.inl hit⟩

theorem EitherCov.ofNew {N : ℕ} {old fresh : ℕ → ℕ → Bool} (h : Cov N fresh) :
    EitherCov N old fresh := by
  intro i hi
  obtain ⟨l,r,lo,up,hit⟩ := h i hi
  exact ⟨l,r,lo,up,Or.inr hit⟩

theorem EitherCov.finish {N a : ℕ} {old fresh : ℕ → ℕ → Bool} (h : Cov a old)
    (tail : ∀ i, a ≤ i → i < N → ∃ l r, l ≤ i ∧ i < r ∧ fresh l r = false) :
    EitherCov N old fresh := by
  intro i hi
  by_cases ha : i < a
  · exact EitherCov.ofOld h i ha
  obtain ⟨l,r,lo,up,hit⟩ := tail i (Nat.le_of_not_lt ha) hi
  exact ⟨l,r,lo,up,Or.inr hit⟩

end SuperpermLowerBounds.Seven.Mixed
