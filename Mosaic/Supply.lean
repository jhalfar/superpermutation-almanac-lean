import Mosaic.Net
import Mosaic.Circle

namespace Triad.Interlace.Mosaic.Lottery
noncomputable section
open scoped Classical
variable {s : ℕ}

def supplied (T : Type) [Fintype T] (s : ℕ) :=
  ∃ A : Bypass.Chart (T ⊕ Bypass.Pad) (s+9),
    3 ^ Fintype.card (T ⊕ Bypass.Pad) ≤ 2^39*s^3 * Fintype.card A.hits ∧
    ∀ c, Fintype.card (A.bad c)*(s-3) ≤ 3*Fintype.card A.hits

theorem sufficient {T : Type} [Fintype T] {M : ℕ} (size : Fintype.card T = s*s)
    (a : ample T s M (s-3)) (big : 3^(s*s) ≤ M * (scale * (Fintype.card (Arc s 1)*s^3))) :
    supplied T s := by
  let N := Fintype.card (Arc s 1)
  let Y := 3^(s*s)
  let U := scale * (N*s^3)
  obtain ⟨A,t,v⟩ := a
  refine ⟨A,?_,v⟩
  have cp : Fintype.card Bypass.Pad = 9 := by
    simp [Bypass.Pad, Color]
  rw [Fintype.card_sum, size,cp,pow_add]
  calc
    Y * 3^9 ≤ M * U * 3^9 := Nat.mul_le_mul_right _ big
    _ = M*N * (scale*s^3*3^9) := by dsimp [U]; ring
    _ ≤ 2 * Fintype.card A.hits * (scale*s^3*3^9) := Nat.mul_le_mul_right _ t
    _ = (2 * scale * 3^9) * (s^3 * Fintype.card A.hits) := by ring
    _ ≤ 2^39 * (s^3 * Fintype.card A.hits) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := (mul_assoc _ _ _).symm

theorem supply [NeZero s] (size : 16 ≤ s) (g : 16 ∣ s) :
    supplied (Fin s × Fin s) s := by
  let N := Fintype.card (Arc s 1)
  let Y := 3^(s*s)
  let U := scale * (N*s^3)
  let M := Y/U+1
  have length : 3*1+(s-3)=s := by omega
  have b := Arc.exact_card length
  have np : 0 < N := by
    have H : 0 < s*((s-3+1)*(s-3+2)) := by positivity
    dsimp [N]
    omega
  have lowN : N ≤ s^3 := by
    apply le_trans (Nat.le_mul_of_pos_right _ (by decide : 0 < 2))
    unfold N
    rw [b]
    calc
      _ ≤ s*(s*s) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
      _ = s^3 := by ring
  have small : (Fintype.card (Fin M) - 1)*scale*(N*s^3) ≤ Y := by
    rw [Fintype.card_fin, mul_assoc]
    exact Nat.div_mul_le_self Y U
  have up : 0 < U := by dsimp [U,scale]; positivity
  have big : Y ≤ M * U := by
    rw [mul_comm M]
    exact (Nat.lt_mul_div_succ Y up).le
  let F := Circle.fixed s
  obtain ⟨p,h⟩ := expected F (Fintype.card_fin s) g lowN small
  have a := limits F p (Fintype.card_fin s) length h
  rw [Fintype.card_fin] at a
  exact sufficient (by rw [Fintype.card_prod,Fintype.card_fin]) a big

end
end Triad.Interlace.Mosaic.Lottery
