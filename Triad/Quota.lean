import Triad.FiniteLaw

-- Open lists must be rarer than uncovered orders by one power of the alphabet size.
namespace Barrier.Lift
noncomputable section

set_option exponentiation.threshold 1100 in
def faultCap : ℕ := 3^700

-- Only the cost of a blocked exit is scaled by this factor.
def premium : ℕ := 1

theorem cap_pos : 1 ≤ (faultCap:ℝ) := by
  exact_mod_cast (show 1≤faultCap from Nat.pow_pos (by decide : 0<3))

variable {N T U E W Q A : ℝ}

theorem split_bill (n : 1≤N) (v : 1≤T) (t : T^10 ≤ N) (a : 0≤A)
    (b : N^4 * W ≤ T^9 * (faultCap * A)) (q : N^4 * Q ≤ 1) (m : U ≤ A*Q+W)
    (e : T^9 * E ≤ premium * W) : N^3 * (U+N*E) ≤ (2+(premium:ℝ)) * faultCap * A := by
  have k : 0<N := by linarith
  have p : 0<T := by linarith
  have g : T^9≤N := (pow_le_pow_right₀ v (by decide : 9≤10)).trans t
  have c := mul_le_mul_of_nonneg_right g (mul_nonneg (Nat.cast_nonneg faultCap) a)
  have f : A ≤ N*(faultCap*A) := by
    have d := one_le_mul_of_one_le_of_one_le n cap_pos
    rw [←mul_assoc]
    exact le_mul_of_one_le_left a d
  have u : N^3*U ≤ 2*faultCap*A := by
    apply le_of_mul_le_mul_left _ k
    have q0 := mul_le_mul_of_nonneg_left q a
    have m0 := mul_le_mul_of_nonneg_left m (pow_nonneg k.le 4)
    linarith only [q0,m0,f,b,c]
  have h : N^4*E ≤ premium*(faultCap*A) := by
    apply le_of_mul_le_mul_left _ (pow_pos p 9)
    linarith only [mul_le_mul_of_nonneg_left e (pow_nonneg k.le 4),
      mul_le_mul_of_nonneg_left b (Nat.cast_nonneg premium)]
  linarith only [u,h]

theorem weighted_bill (n : 1≤N) (v : 1≤T) (t : T^10 ≤ N) (_a : 0≤A)
    (w : 0≤W) (b : N^4 * W ≤ T^9 * (faultCap * A)) :
    2*T^2*N^2*W ≤ 2*faultCap*A := by
  have k : 0<N := by linarith
  have p : 0<T := by linarith
  have g : T^11 ≤ N^2 := by
    rw [show (11:ℕ)=10+1 by decide,pow_succ,pow_two]
    exact mul_le_mul t ((le_self_pow₀ v (by decide : (10:ℕ)≠0)).trans t) p.le k.le
  apply le_of_mul_le_mul_left _ (pow_pos p 9)
  linarith only [mul_le_mul_of_nonneg_right g (mul_nonneg (pow_nonneg k.le 2) w),b]

end
end Barrier.Lift
