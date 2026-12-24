import Mosaic.Abundant
import Mosaic.Circle

namespace Triad.Interlace.Mosaic
noncomputable section
open scoped Classical

theorem roundSupply {h : ℕ} (even : 4 ≤ h) :
    Abundant (2^h) 1 (2^h-3) (2^(6*h+20)) := by
  let s := 2^h
  have t : 16 ≤ s := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) even
  have sp : 0 < s := by omega
  have length : 3*1+(s-3)=s := by omega
  have b := Arc.exact_card length
  have z : 0 < Fintype.card (Arc s 1) := by
    have j : 0 < s*((s-3+1)*(s-3+2)) := by
      have : 0<s := by omega
      positivity
    omega
  have scale : 256 * (2*Fintype.card (Arc s 1) +
      s*s*(3*3)*(3*s*(s-3))) ≤ 8192*s^4 := by
    have ub : 2*Fintype.card (Arc s 1) ≤ s^4 := by
      rw [mul_comm 2,b]
      calc
        _ ≤ s*(s*s) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
        _ = s^3 := by ring
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
    have v := Nat.mul_le_mul_left (s*s*(3*3)) (Nat.mul_le_mul_left (3*s) (show s-3 ≤ s by omega))
    apply (Nat.mul_le_mul_left _ (Nat.add_le_add ub v)).trans
    ring_nf
    exact Nat.mul_le_mul_left _ (by decide)
  have size : 2^(6*h+20) = 8192*s^4*128*(s*s) := by
    rw [mul_comm 6 h,pow_add,pow_mul]
    unfold s
    ring
  rw [size]
  exact mosaic (Circle.fixed s) (Fintype.card_fin s) (pow_dvd_pow 2 even)
    (by omega) z (by positivity) scale

end
end Triad.Interlace.Mosaic
