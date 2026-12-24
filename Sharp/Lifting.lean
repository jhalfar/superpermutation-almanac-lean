-- Adapted from Jakub Halfar's L-0046 for the intermediate range. See NOTICE.
import Sharp.Drift

open Finset
namespace TwoErasures

namespace QuotientGrid

variable {d s l h m L p D : ℕ}


def box (l : ℕ) (v : Vec d) : Prop := ∀ i, 0 ≤ v i ∧ v i < l

theorem small_of_box {x : Vec d} (a : box l x) : Small (2*l) x := by
  intro i
  have := a i
  rw [abs_le]
  omega

theorem diff_small {x y : Vec d} (a : box (2*l) x) (b : box (2*l) y) :
    Small (2*l) (x-y) := by
  intro i
  have u := a i
  have t := b i
  rw [abs_le,Pi.sub_apply]
  omega

theorem sq_bound {x : Vec d} (a : box l x) : |square x| ≤ d*((2*l:ℕ):ℤ)^2 := by
  simpa [inner,square,pow_two] using prod_small x x (small_of_box a) (small_of_box a)

theorem coordinate {x : Vec d} (a : square x ≤ 1) (i : Fin d) : |x i| ≤ 1 := by
  by_cases e : x i=0
  · simp [e]
  rcases (axis x a e).1 with t|t <;> simp [t]

theorem unroll_linear {X Y A B f y z : Vec d} (a : box l A) (b : box l B)
    (hx : box l X) (hy : box l Y) (step : square f ≤ 1)
    (end₁ : box (2*l) y) (end₂ : box (2*l) z)
    (code : ∀ i, ((4*l:ℕ):ℤ) ∣ (X-A+(Y-B)+f+(y-z)) i) :
    X-A+(Y-B)+f+(y-z)=0 := by
  funext i
  apply Int.eq_zero_of_abs_lt_dvd (code i)
  have ha := a i
  have hb := b i
  have cx := hx i
  have cy := hy i
  have c := abs_le.mp (coordinate step i)
  have d1 := end₁ i
  have d2 := end₂ i
  simp only [abs_lt,Pi.add_apply,Pi.sub_apply]
  omega
#print axioms TwoErasures.QuotientGrid.unroll_linear

theorem unroll_quadratic {X Y A B f F : Vec d} (a : box l A) (b : box l B)
    (hx : box l X) (hy : box l Y) (step : Small (2*l) f) (jump : Small (2*l) F)
    (cap : 8*d*(2*l)^2 < L)
    (code : (L:ℤ) ∣ square X-square A+(square Y-square B)+2*inner X f+2*inner A F) :
    square X-square A+(square Y-square B)+2*inner X f+2*inner A F=0 := by
  apply Int.eq_zero_of_abs_lt_dvd code
  have t : 8*((d:ℤ)*((2*l:ℕ):ℤ)^2) < L := by
    rw [←mul_assoc]
    exact_mod_cast cap
  have ha := abs_le.mp (sq_bound a)
  have hb := abs_le.mp (sq_bound b)
  have cx := abs_le.mp (sq_bound hx)
  have cy := abs_le.mp (sq_bound hy)
  have s1 := abs_le.mp (prod_small _ _ (small_of_box hx) step)
  have s2 := abs_le.mp (prod_small _ _ (small_of_box a) jump)
  rw [abs_lt]
  omega
#print axioms TwoErasures.QuotientGrid.unroll_quadratic
theorem short_square {x : Vec d} (a : Small l x) :
    |square x| ≤ d*(l:ℤ)^2 := by
  simpa [inner,square,pow_two] using prod_small x x a a

theorem narrow_energy {X Y A B f F : Vec d} {E : ℕ}
    (a : box l A) (b : box l B) (hx : box l X) (hy : box l Y)
    (step : square f ≤ 1) (cap : 2*d*l^2 < E)
    (linear : X-A+(Y-B)+f+F=0)
    (code : (E:ℤ) ∣ square X-square A+(square Y-square B)+2*inner X f+2*inner A F) :
    square (X-A+f)+square (Y-A)=square f+square (B-A) := by
  have sm (v w e : Vec d) (v0 : box l v) (w0 : box l w) (s : square e ≤ 1) :
      Small l (v-w+e) := by
    intro i
    have := v0 i
    have := w0 i
    have := abs_le.mp (coordinate s i)
    simp only [abs_le,Pi.add_apply,Pi.sub_apply]
    omega
  have left := abs_le.mp (short_square (sm X A f hx a step))
  have s0 : square (0 : Vec d) ≤ 1 := by simp [square]
  have right := abs_le.mp (short_square (sm Y A 0 hy a s0))
  rw [add_zero] at right
  have eq : square (X-A+f)+square (Y-A)-(square f+square (B-A)) =
      square X-square A+(square Y-square B)+2*inner X f+2*inner A F -
      2*inner A (X-A+(Y-B)+f+F) := by
    simp only [inner,square,Pi.sub_apply,Pi.add_apply,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [linear,inner_zero_right,mul_zero,sub_zero] at eq
  have dv := eq.symm ▸ code
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_abs_lt_dvd dv
  have r : 2*((d:ℤ)*(l:ℤ)^2) < E := by
    rw [←mul_assoc]
    exact_mod_cast cap
  have b₁ := abs_le.mp (short_square (sm B A 0 b a s0))
  have b₂ := abs_le.mp (short_square (sm A A f a a step))
  rw [add_zero] at b₁
  rw [sub_self,zero_add] at b₂
  rw [abs_lt]
  have := square_nonneg (X-A+f)
  have := square_nonneg (Y-A)
  have := square_nonneg f
  have := square_nonneg (B-A)
  omega

end QuotientGrid
end TwoErasures
