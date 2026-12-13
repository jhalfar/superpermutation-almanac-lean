import Sharp.Colors
import Sharp.Fraction
import Sharp.Half

open Finset

namespace TwoErasures

namespace QuotientGrid


open Census Round4.Rate

variable {d n l M : ℕ}

theorem Window.supply (g : Window d n l) (top : n≤2*M)
    (bound : M ≤ n) (div : 2*l^d+1 ∣ M) : Supply M (2*l^d) (taxes d) := by
  obtain ⟨R,m⟩ := g.margins top
  have hi := bound.trans g.estimate
  have big := g.dim
  have := g.side
  obtain ⟨p,q,z⟩ := g.precision
  obtain ⟨C,c,f,size,good⟩ := coloring (by omega : 0 < l) (le_refl (l^d)) (g.tour_size bound m) p q z
  exact (m.abundant hi).choose (by have := m.cuts;omega) div hi f good
    ((Nat.mul_le_mul_left _ size).trans g.invoices)

theorem obtain_upper (g : Regime d n) : Upper n (dyadic d n) := by
  obtain ⟨l,h⟩ := window_exists g
  exact (h.stage (fun _ => h.supply)).increase h.rate_upper

theorem obtain_lower (g : Regime d n) :
    referenceLength n - (n-4).factorial*dyadic d n ≤ ConstAsym.L n := by
  obtain ⟨l,h⟩ := window_exists g
  have lo : (16:ℝ) ≤ n := by exact_mod_cast g.huge
  have np : 0<(n:ℝ) := by linarith
  have a : 2/((n:ℝ)-4) ≤ 1/Real.sqrt n := by
    rw [div_le_div_iff₀ (by linarith) (Real.sqrt_pos.mpr np)]
    nlinarith [Real.sq_sqrt np.le, sq_nonneg (Real.sqrt n-2)]
  have lower := ConstAsym.lower2_ratio (n:=n) (by have := g.huge;omega)
  unfold SuperpermutationBounds.F3 at lower
  have r := (Rat.cast_le (K:=ℝ)).mpr lower
  push_cast at r
  have fact : 0<((n-4).factorial:ℝ) := by positivity
  unfold referenceLength baseline
  linarith only [(le_div_iff₀ fact).mp r,mul_le_mul_of_nonneg_right (a.trans h.rate_lower) fact.le]
#print axioms TwoErasures.QuotientGrid.obtain_upper
#print axioms TwoErasures.QuotientGrid.obtain_lower

theorem dyadic_length (t : 2^262144 ≤ n) :
    |(ConstAsym.L n:ℝ)-referenceLength n| ≤ (n-4).factorial*dyadic (dimension n) n := by
  have g := dim_bounds t
  obtain ⟨w,c,f⟩ := obtain_upper g
  have h : (ConstAsym.L n:ℝ) ≤ w.length := by exact_mod_cast ConstAsym.L_le_length c
  apply abs_le.mpr
  constructor
  · linarith only [obtain_lower g]
  · unfold referenceLength
    linarith only [h,f]

theorem simple_length (t : 2^262144 ≤ n) :
    |(ConstAsym.L n:ℝ)-referenceLength n| ≤ (n-4).factorial*(n:ℝ)^(-(63/128:ℝ)) := by
  exact (dyadic_length t).trans (mul_le_mul_of_nonneg_left (simple t) (by positivity))
#print axioms TwoErasures.QuotientGrid.dyadic_length
#print axioms TwoErasures.QuotientGrid.simple_length
end QuotientGrid
end TwoErasures
