import Seven.Levels

/-! Explicit bounds at each arithmetic state. The proof uses
the cap for the segment ending at a possible later cut. -/

namespace SuperpermLowerBounds.Seven

open PS (TRow IsSeq holesT linksT)
open KS (phiAt hdK revA potN potS fK cutF codeF RuleK)

variable {k : ℕ}
open KS (minLe tabA tab2 look2 minLe_le)

theorem possible_le (J : Task) {t v u : ℕ} (a : t+u ≤ v) (b : v ≤ t+u+1) (r d y : ℕ) :
    min (J.P v y) (r + J.P u (y-d)) ≤ possible J t r d v y := by
  apply min_le_min le_rfl
  apply Nat.add_le_add_left
  by_cases q : u=v-t
  · rw [q]
    exact le_max_left _ _
  have e : u=v-t-1 := by omega
  rw [e]
  exact le_max_right _ _

theorem previous_le (C : Scale) (J : Task) {d x : ℕ} (e t : ℕ) (a : d ≤ x)
    (b : J.lo ≤ x) (c : x ≤ J.hi) :
    previous C J e t d ≤ projected C J e t d x := by
  exact minLe_le c (by simp [a,b])

theorem tables_sound (C : Scale) (J : Task) (init : 0 ≤ previous C J 0 0 0) :
    Sound C J (tables C J) := by
  constructor
  · intro x l r
    exact init.trans (previous_le C J 0 0 (Nat.zero_le _) l r)
  · intro e t d x _ _ a b c
    exact previous_le C J e t a b c
  intro t r d v y u a b c l h
  simp only [tables,future]
  refine (minLe_le (x:=v) c (by simp; omega)).trans ?_
  refine (minLe_le (x:=y) h (by simp [l])).trans ?_
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (possible_le J a b r d y))
    (by positivity)) _

theorem lookup_eq {α : Type} [Inhabited α] (A B W : ℕ) (fn : ℕ → ℕ → ℕ → α) :
    lookup A B W (tabA A B W fn) fn = fn := by
  funext t r d
  unfold lookup
  split
  · rename_i h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact KS.tabA_get A B W fn h.1.1 h.1.2 h.2
  rfl

theorem cached_eq (C : Scale) (J : Task) : cached C J = tables C J := by
  simp only [cached,lookup_eq,tables]

end SuperpermLowerBounds.Seven
