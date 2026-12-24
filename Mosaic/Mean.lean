import Mosaic.Cost

namespace Triad.Interlace.Mosaic
noncomputable section
open scoped Classical
open Finset
namespace Lottery

theorem combine {u y r k a p d h f n m : ℕ} (u0 : 0 < u) (y0 : 0 < y)
    (bound : p * u ≤ m * h * (d*f)) (fee : f*y ≤ a*n*r*u) (small : h*k*r ≤ y) :
    k*p ≤ a*(m*n*d) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos u0 y0)
  calc
    _ = k * (p*u) * y := by ring
    _ ≤ k * (m*h*(d*f)) * y := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ bound)
    _ = (k*m*h*d) * (f*y) := by ring
    _ ≤ (k*m*h*d) * (a*n*r*u) := Nat.mul_le_mul_left _ fee
    _ = a * (m*n*d) * (u*(h*k*r)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ small)

theorem low {T : Type} [Fintype T] [Nonempty T] (f : T → ℕ) {b : ℕ}
    (h : ∑ p, f p ≤ b * Fintype.card T) : ∃ p, f p ≤ b := by
  by_contra! no
  have t : ∑ _p : T, b < ∑ p, f p := by
    exact sum_lt_sum_of_nonempty univ_nonempty (fun p _ => no p)
  simp only [sum_const, card_univ] at t
  change Fintype.card T * b < ∑ p, f p at t
  exact not_lt_of_ge h (by rwa [mul_comm b])

def scale : ℕ := 2^23

variable {s : ℕ} {I J : Type} [Fintype I] [Fintype J] [NeZero s] (F : Faithful s 1 I)

theorem expected (l : Fintype.card I = s) (g : 16 ∣ s) (b : Fintype.card (Arc s 1) ≤ s^3)
    (small : (Fintype.card J - 1)*scale*(Fintype.card (Arc s 1)*s^3) ≤ 3^(s*s)) :
    ∃ p : J → Layout I s, 2 * (toll2 (charge2 F) p + toll3 (charge3 F) p) ≤
      Fintype.card J * Fintype.card (Arc s 1) := by
  let V := Fintype.card (Layout I s)
  let A := Fintype.card (Arc s 1)
  let Y := 3^(s*s)
  let D := Fintype.card (J → Layout I s)
  have vp : 0 < V := Fintype.card_pos
  have yp : 0 < Y := Nat.pow_pos (by decide)
  have c2 := combine (pow_pos vp 2) yp (joint2 (J:=J) (charge2 F)).le
    (a:=2685632) (n:=A) (r:=A*s^3)
    ((norm2 F l g b).trans (le_of_eq (by dsimp [V,A]; ring))) small
  have s3 : (Fintype.card J-1)^2 * scale^2 * (A*s^3)^2 ≤ Y^2 := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left small 2
  have c3 := combine (pow_pos vp 3) (pow_pos yp 2) (joint3 (J:=J) (charge3 F))
    (a:=18489212928) (n:=A) (r:=(A*s^3)^2)
    ((norm3 F l g).trans (le_of_eq (by dsimp [V,A]; ring))) s3
  apply low (fun p : J → Layout I s => 2 * (toll2 (charge2 F) p + toll3 (charge3 F) p))
  rw [← mul_sum, sum_add_distrib]
  let X := ∑ p : J → Layout I s, toll2 (charge2 F) p
  let Z := ∑ p : J → Layout I s, toll3 (charge3 F) p
  let B := Fintype.card J * A * D
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < scale^2)
  calc
    scale^2 * (2*(X+Z)) = 2*(scale*(scale*X) + scale^2*Z) := by ring
    _ ≤ 2*(scale*(2685632*B) + 18489212928*B) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ c2) c3)
    _ = (2 * (scale*2685632 + 18489212928)) * B := by ring
    _ ≤ scale^2 * B := Nat.mul_le_mul_right _ (by decide)

end Lottery
end
end Triad.Interlace.Mosaic
