import Seven.FusePlan

namespace SuperpermLowerBounds.Seven.Mixed

/-- The parts below `a` are closed, each by one of three searches for the same statement. -/
def Upto (a : ℕ) (old ride fuse : ℕ → ℕ → Bool) : Prop :=
  ∀ i < a, ∃ l r, l ≤ i ∧ i < r ∧ (old l r = false ∨ ride l r = false ∨ fuse l r = false)

theorem Upto.zero (old ride fuse : ℕ → ℕ → Bool) : Upto 0 old ride fuse :=
  fun i hi => absurd hi (Nat.not_lt_zero i)

theorem Upto.old {a b : ℕ} {old ride fuse : ℕ → ℕ → Bool} (h : Upto a old ride fuse)
    (hn : old a b = false) : Upto b old ride fuse := by
  intro i hi
  by_cases ha : i < a
  · exact h i ha
  exact ⟨a,b,Nat.le_of_not_lt ha,hi,Or.inl hn⟩

theorem Upto.fuse {a b : ℕ} {old ride fuse : ℕ → ℕ → Bool} (h : Upto a old ride fuse)
    (hn : fuse a b = false) : Upto b old ride fuse := by
  intro i hi
  by_cases ha : i < a
  · exact h i ha
  exact ⟨a,b,Nat.le_of_not_lt ha,hi,Or.inr (Or.inr hn)⟩

end SuperpermLowerBounds.Seven.Mixed
