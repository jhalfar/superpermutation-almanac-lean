import Mosaic.Lottery

namespace Triad.Interlace.Mosaic
noncomputable section
open scoped Classical
open Finset
variable {s : ℕ} {I : Type} [Fintype I] (F : Faithful s 1 I)

def twinFee (p : Layout I s × Layout I s) :=
  ∑ x : Arc s 1, ∑ z ∈ within x, if pair2 F x z p then 1 else 0

def trioFee (p : TrioLayout I s) :=
  ∑ x : Arc s 1, ∑ z ∈ within x, if pair3 F x z p then 1 else 0

def charge2 (p : Layout I s × Layout I s) :=
  Fintype.card (Arc s 1) * (if clash F p.1 p.2 then 1 else 0) +
  37 * s * (faces F p.1 p.2).card + 3 * s^2 * twinFee F p

def charge3 (p : TrioLayout I s) := 3 * s^2 * trioFee F p

theorem total_twins : ∑ p, twinFee F p = nearSecondCount F := by
  unfold twinFee nearSecondCount
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [sum_boole]
  exact (Fintype.card_subtype _).symm

theorem total_trios : ∑ p, trioFee F p = nearThirdCount F := by
  unfold trioFee nearThirdCount
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [sum_boole]
  exact (Fintype.card_subtype _).symm

theorem price2 :
    (∑ p, charge2 F p) = Fintype.card (Arc s 1) * edges (clash F) +
      37 * s * hits F + 3 * s^2 * nearSecondCount F := by
  simp only [charge2, sum_add_distrib, ← mul_sum, total_twins]
  have e : (∑ p : Layout I s × Layout I s, if clash F p.1 p.2 then 1 else 0) = edges (clash F) := by
    rw [Fintype.sum_prod_type]
    simp only [sum_boole, edges, near, Nat.cast_id]
  rw [e, Fintype.sum_prod_type]
  rfl

theorem price3 :
    (∑ p, charge3 F p) = 3 * s^2 * nearThirdCount F := by
  simp only [charge3, ← mul_sum, total_trios]

theorem norm2 (l : Fintype.card I = s) (g : 16 ∣ s) (b : Fintype.card (Arc s 1) ≤ s^3) :
    (∑ p, charge2 F p) * 3^(s*s) ≤
    2685632 * Fintype.card (Arc s 1)^2 * s^3 * Fintype.card (Layout I s)^2 := by
  let A := Fintype.card (Arc s 1)
  rw [price2, add_mul, add_mul, mul_assoc A, mul_assoc (37*s), mul_assoc (3*s^2)]
  have c := Nat.mul_le_mul b (normalized F l g)
  have d := Nat.mul_le_mul_left (37*s) (normalized_hits F l g)
  have e := Nat.mul_le_mul_left (3*s^2) (near_second_bound F l g)
  apply (Nat.add_le_add (Nat.add_le_add c d) e).trans
  apply le_of_eq
  ring

theorem norm3 (l : Fintype.card I = s) (g : 16 ∣ s) :
    (∑ p, charge3 F p) * (3^(s*s))^2 ≤
    18489212928 * Fintype.card (Arc s 1)^3 * s^6 * Fintype.card (Layout I s)^3 := by
  rw [price3, mul_assoc (3*s^2)]
  apply (Nat.mul_le_mul_left _ (near_third_bound F l g)).trans
  apply le_of_eq
  ring

end
end Triad.Interlace.Mosaic
