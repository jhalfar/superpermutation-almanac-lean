import Mosaic.Earnings
import Mosaic.Overlay

namespace Triad.Interlace.Mosaic
noncomputable section
open scoped Classical
open Finset
variable {s a L k : ℕ} {I : Type} [Fintype I]

def Abundant (s a L n : ℕ) :=
  ∃ (I B C : Type) (_ : Fintype I) (_ : Fintype B)
    (P : Pack s a I B C) (_ : Stencil L P),
    Fintype.card I=n ∧ P.dense 128 ∧ P.Short s

theorem mosaic (F : Faithful s a I) (l : Fintype.card I=s) (g : 16 ∣ s)
    (q : 0 < s) (h : 0 < Fintype.card (Arc s a)) (j : 0 < k)
    (scale : 256 * (2*Fintype.card (Arc s a) + s*s*(3*3)*(3*s*L)) ≤ k) :
    Abundant s a L (k*128*(s*s)) := by
  obtain ⟨t,v,w⟩ := draft F L l g q h
  obtain ⟨P,d,e⟩ := choose_pack F v h
  have size : Fintype.card (I × Fin s) = s*s := by rw [Fintype.card_prod,l,Fintype.card_fin]
  let r := k*128
  have z : NeZero r := ⟨(Nat.mul_pos j (by decide : 0 < 128)).ne'⟩
  let S : Stencil L (P.series r) := P.overlay (marks F) (marks_small F v) e
  refine ⟨Fin r × (I × Fin s),P.Batch r,(t → Color) × Color × Color,
    inferInstance,inferInstance,P.series r,S,?_,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_fin,size]
  · apply trials P k 128 j
    rw [size,Fintype.card_coe]
    exact w.trans (Nat.mul_le_mul_right _ scale)
  have f := Pack.short_series d r
  rw [l] at f
  exact f

theorem supply {h : ℕ} (even : 4 ≤ h) :
    Abundant (4*2^h) (2^h) (2^h) (2^(6*(h+2)+18)) := by
  obtain ⟨I,_,F,l⟩ := literal (singles h)
  let u := 2^h
  have q : 0 < u := Nat.pow_pos (by decide)
  have length : 3*u+u=4*u := by omega
  have b := Arc.exact_card length
  have z : 0 < Fintype.card (Arc (4*2^h) (2^h)) := by
    have j : 0 < 4*u*((u+1)*(u+2)) := by positivity
    change 0 < Fintype.card (Arc (4*u) u)
    omega
  have m : 16 ∣ 4*u := dvd_mul_of_dvd_right
    (show 2^4 ∣ 2^h from pow_dvd_pow _ even) _
  have scale : 256 * (2*Fintype.card (Arc (4*u) u) +
      (4*u)*(4*u)*(3*3)*(3*(4*u)*u)) ≤ 2048*(4*u)^4 := by
    have ub : 2*Fintype.card (Arc (4*u) u) ≤ 24*u^4 := by
      rw [mul_comm 2,b]
      calc
        _ ≤ 4*u*((2*u)*(3*u)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
        _ = 24*u^3 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right q (by decide))
    apply (Nat.mul_le_mul_left _ (Nat.add_le_add_right ub _)).trans
    ring_nf
    exact Nat.mul_le_mul_left _ (by decide)
  have size : 2^(6*(h+2)+18) = 2048*(4*u)^4*128*(4*u*(4*u)) := by
    rw [show 6*(h+2)+18=h*6+30 by omega,pow_add,pow_mul]
    unfold u
    ring
  rw [size]
  exact mosaic F l m (by change 0<4*u;omega) z (by positivity) scale

end
end Triad.Interlace.Mosaic
