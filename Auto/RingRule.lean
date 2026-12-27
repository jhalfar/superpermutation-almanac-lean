import Auto.Ring

/-!
# The rule of FR for a bound `G`, from a table

`row r` has the bit `d` for `PS.ringBad PRtab G` and the bit `G + 1 + d` for `PS.ringKeep Mtab PRtab G`, for `r < 135` and
`d ≤ G`. `ringChkG` is the check of one entry; `rBadG_eq` and `rKeepG_eq` follow.
-/

namespace SuperpermLowerBounds
namespace Auto

open Cert

/-- `PS.ringBad PRtab G`, read from the table (above it: at least 2 rows and at most `G` holes). -/
def rBadG (row : Nat → Nat) (G _t r d : Nat) : Bool :=
  bif Nat.blt r 135 && Nat.ble d G then Nat.beq (row r / 2 ^ d % 2) 1 else Nat.ble 2 r && Nat.ble d G

/-- `PS.ringKeep Mtab PRtab G`, read from the table (above it: never). -/
def rKeepG (row : Nat → Nat) (G _t r d : Nat) : Bool :=
  bif Nat.blt r 135 && Nat.ble d G then Nat.beq (row r / 2 ^ (G + 1 + d) % 2) 1 else false

/-- `ringKeep` in closed form: the least target `T` is `max pr r + 1`. -/
def ringKeepC (G r d : Nat) : Bool :=
  (List.range (G + 1)).any fun H => Nat.ble d H &&
    (Nat.ble (max (T5899.PRtab.getD H 0) r + 1) (T5899.Mtab.getD H 0) &&
     Nat.ble (max (T5899.PRtab.getD H 0) r + 1) (r + T5899.Mtab.getD (H - d) 0) &&
     Nat.ble (d * (max (T5899.PRtab.getD H 0) r + 1)) (r * H))

/-- The check of one entry. -/
def ringChkG (row : Nat → Nat) (G r d : Nat) : Bool :=
  (rBadG row G 0 r d == PS.ringBad T5899.PRtab G 0 r d) && (rKeepG row G 0 r d == ringKeepC G r d)

theorem ringKeepC_eq (G r d : ℕ) : ringKeepC G r d = PS.ringKeep T5899.Mtab T5899.PRtab G 0 r d := by
  unfold ringKeepC PS.ringKeep
  congr 1
  funext H
  rw [inner_eq, ble_decide d H]

section

variable {row : ℕ → ℕ} {G : ℕ} (hc : ∀ r d, r < 135 → d ≤ G → ringChkG row G r d = true)
include hc

theorem rBadG_eq : rBadG row G = PS.ringBad T5899.PRtab G := by
  funext t r d
  by_cases hin : r < 135 ∧ d ≤ G
  · have h := hc r d hin.1 hin.2
    unfold ringChkG at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1
  · unfold rBadG PS.ringBad
    have e : (Nat.blt r 135 && Nat.ble d G) = false := by
      cases h1 : Nat.blt r 135 <;> cases h2 : Nat.ble d G
      all_goals first | rfl | exact absurd ⟨by simpa [Nat.blt_eq] using h1, by simpa [Nat.ble_eq] using h2⟩ hin
    rw [e, Bool.cond_false]
    rw [ble_decide, ble_decide]
    by_cases hd : d ≤ G
    · have hr : 135 ≤ r := by omega
      have := prtab_le d
      rw [decide_eq_true (show 2 ≤ r by omega), decide_eq_true hd,
        decide_eq_true (show T5899.PRtab.getD d 0 < r by omega)]
      rfl
    · rw [decide_eq_false hd]
      simp

theorem rKeepG_eq : rKeepG row G = PS.ringKeep T5899.Mtab T5899.PRtab G := by
  funext t r d
  by_cases hin : r < 135 ∧ d ≤ G
  · have h := hc r d hin.1 hin.2
    unfold ringChkG at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have e1 : rKeepG row G t r d = rKeepG row G 0 r d := rfl
    have e2 : PS.ringKeep T5899.Mtab T5899.PRtab G t r d = PS.ringKeep T5899.Mtab T5899.PRtab G 0 r d := rfl
    rw [e1, e2, h.2, ringKeepC_eq]
  · unfold rKeepG
    have e : (Nat.blt r 135 && Nat.ble d G) = false := by
      cases h1 : Nat.blt r 135 <;> cases h2 : Nat.ble d G
      all_goals first | rfl | exact absurd ⟨by simpa [Nat.blt_eq] using h1, by simpa [Nat.ble_eq] using h2⟩ hin
    rw [e, Bool.cond_false]
    symm
    unfold PS.ringKeep
    rw [List.any_eq_false]
    intro H hH
    simp only [List.mem_range] at hH
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, List.any_eq_true, List.mem_range, not_exists]
    intro hdH T hT h1 h2
    have := mtab_le H
    have : ¬ d ≤ G ∨ 135 ≤ r := by omega
    omega

end

end Auto
end SuperpermLowerBounds
