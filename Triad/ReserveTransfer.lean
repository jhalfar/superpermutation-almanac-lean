import Triad.Quota
import Triad.ReserveCounts

-- Keep the population factors until the reserve estimate has cancelled them.
namespace Barrier.Sampling
noncomputable section
open Real Nat Reserve Lift Assemble
open scoped Classical
variable {r : Rates} {g A b n s k T : ℕ} {v p : ℝ}

theorem Composition.tight_pair (h : Composition r g A b n) (s : ℕ) :
    (orderings g A b:ℝ)≤27*scale A*scale b*n.factorial*mass r g A b s*(3^s)^A := by
  have p := h.alphabet
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<(n:ℝ)^n)
  rw [mul_assoc _ (((3:ℝ)^s)^A),mul_assoc _ (mass r g A b s),←mul_assoc (mass _ _ _ _ _),
    h.reweight]
  unfold orderings
  push_cast
  exact (sharp_penalty p h.size).trans_eq (by ring)

theorem Composition.restricted_pair (h : Composition r g A b n) (e : 2≤n) (f : n≤2*g)
    (q : 0≤p) (u : 128*(n:ℝ)^4*T*(scale A * scale b)*p≤2*((T:ℝ)^9*faultCap))
    (m : (g:ℝ)*v*mass r g A b s≤orderings g A b*p) :
    ((T:ℝ)*n^4)*(v/(3^s)^A)≤(T:ℝ)^9*(faultCap*(volume n:ℝ)) := by
  have sp := scale_pos A
  have sq := scale_pos b
  have t := m.trans (mul_le_mul_of_nonneg_right (h.tight_pair s) q)
  have y : (g:ℝ)*v≤27*scale A*scale b*n.factorial*(3^s)^A*p := by
    apply le_of_mul_le_mul_right _ (h.positive s)
    exact t.trans_eq (by ac_rfl)
  have k : n.factorial=n*volume n := by
    unfold volume
    cases n
    · omega
    exact Nat.factorial_succ _
  rw [k,Nat.cast_mul] at y
  have a : (n:ℝ)≤2*g := by exact_mod_cast f
  have hb : v≤54*scale A*scale b*volume n*(3^s)^A*p := by
    have d := y.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right a (Nat.cast_nonneg _)) (by positivity))
        (by positivity)) q)
    apply le_of_mul_le_mul_left _ (by exact_mod_cast h.pos : 0<(g:ℝ))
    exact d.trans_eq (by ring)
  have b2 : ((T:ℝ)*n^4)*(54*scale A*scale b*p)≤(T:ℝ)^9*faultCap := by
    have w : 0≤(n:ℝ)^4*T*(scale A * scale b)*p := by positivity
    linarith only [u,w]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<(3^s)^A)
  rw [mul_assoc ((T:ℝ)*n^4),div_mul_cancel₀ _ (by positivity)]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ)≤(T:ℝ)*n^4)
    _ = (((T:ℝ)*n^4)*(54*scale A*scale b*p))*((volume n:ℝ)*(3^s)^A) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right b2 (by positivity : 0≤(volume n:ℝ)*(3^s)^A)).trans_eq (by ring)

theorem Composition.scale_le (h : Composition r g A b n) :
    scale A * scale b ≤ (n:ℝ) := by
  have u := h.size
  have t := h.pos
  have w : (A:ℝ)+1≤n := by exact_mod_cast (show A+1≤n by omega)
  have y : (b:ℝ)+1≤n := by exact_mod_cast (show b+1≤n by omega)
  exact (mul_le_mul (Real.sqrt_le_sqrt w) (Real.sqrt_le_sqrt y) (by positivity) (by positivity)).trans_eq
    (Real.mul_self_sqrt (by positivity))

theorem Composition.reserved_price (h : Composition r g A b n) (e : 2≤n) (f : 98*n≤100*g)
    (d : k≤g) (l : 2*(g-k)≤n+1)
    (x : ℕ) (u : x≤A) (y : ℕ) (w : y≤b) :
    scale A * scale b * weight r k x y ≤ 1200 := by
  have eq := h.size
  have p := h.alphabet
  refine upper_mass (n:=n) r (by omega) (by omega) (by omega) u w ?_ ?_
  · rw [h.second,mul_div_cancel₀ _ (by positivity)]
  rw [h.third,mul_div_cancel₀ _ (by positivity)]

theorem Composition.bill (h : Composition r g A b n) {p q w z : ℝ} (f : q≥0)
    (u : 262144*(n:ℝ)^4*T*p≤(T:ℝ)^9*faultCap) (v : 128*(n:ℝ)^5*T*q≤(T:ℝ)^9*faultCap)
    (j : scale A * scale b * w ≤ 1200 * p) (e : z ≤ w + q) (s0 : 0≤p) :
    128*(n:ℝ)^4*T*(scale A * scale b)*z ≤ 2*((T:ℝ)^9*faultCap) := by
  have s := scale_pos A
  have b0 := scale_pos b
  let c := 128*(n:ℝ)^4*T
  have l : 0 ≤ c := by unfold c;positivity
  have k := mul_le_mul_of_nonneg_left j l
  have m := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.scale_le f) l
  have cp := mul_nonneg l s0
  have g : c * (scale A * scale b) * z ≤ c * (scale A * scale b) * (w+q) :=
    mul_le_mul_of_nonneg_left e (by positivity)
  unfold c at *
  linarith only [g,k,m,cp,u,v]

end
end Barrier.Sampling
