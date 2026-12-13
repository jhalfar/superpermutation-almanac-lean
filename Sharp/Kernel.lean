import Sweep.Grid

open Finset
namespace TwoErasures

variable {d : ℕ}

abbrev Vec (d : ℕ) := Fin d → ℤ

def square (x : Vec d) : ℤ := ∑ i, x i ^ 2

def inner (x y : Vec d) : ℤ := ∑ i, x i * y i

theorem signed_steps (x u : Vec d) (hu : ∀ i, |u i| ≤ 1) :
    0 ≤ 4*square x + 2*inner x u ∧
    (4*square x + 2*inner x u = 0 → x=0) := by
  have first : 0 ≤ square x + inner x u := by
    rw [square,inner,←sum_add_distrib]
    apply sum_nonneg
    intro i _
    have hi := abs_le.mp (hu i)
    rcases le_or_gt 0 (x i) with h | h
    · rcases h.eq_or_lt with e|e
      · simp [← e]
      · nlinarith [mul_nonneg h (show 0≤u i+1 by omega),mul_nonneg h (show 0≤x i-1 by omega)]
    · nlinarith [mul_nonneg (show 0≤-x i by omega) (show 0≤1-u i by omega),
        mul_nonneg (show 0≤-x i by omega) (show 0≤-x i-1 by omega)]
  have nonneg : 0 ≤ square x := sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨by linarith,?_⟩
  intro e
  funext i
  have bound : x i ^ 2 ≤ square x := single_le_sum (f:=fun i => (x i)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  change x i=0
  nlinarith only [first,e,bound,sq_nonneg (x i)]

theorem strict_axis {q : ℕ} (a b y : ℤ)
    (close : 2*|b-a| < q) (res : (q:ℤ) ∣ y-b) (ne : y≠b) :
    (b-a)^2 < (y-a)^2 := by
  have sep : |b-a| < |y-a| := by
    by_contra! h
    have m : |y-b| < (q:ℤ) := by
      have hb := abs_le.mp h
      have ha := abs_le.mp (le_refl |b-a|)
      rw [abs_lt]
      omega
    exact ne (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd res m))
  nlinarith only [sq_abs (b-a),sq_abs (y-a),pow_lt_pow_left₀ sep (abs_nonneg _) (by decide : (2:ℕ)≠0)]

theorem odd_step {q : ℕ} (a b y : Vec d)
    (close : ∀ i, 2*|b i-a i| < q) (res : ∀ i, (q:ℤ) ∣ y i-b i) :
    square (b-a) ≤ square (y-a) ∧ (square (b-a) = square (y-a) → y=b) := by
  by_cases same : y=b
  · simp [same]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp same
  have lt : square (b-a)<square (y-a) := by
    refine sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ _,strict_axis _ _ _ (close i) (res i) hi⟩
    by_cases h : y j=b j
    · simp [h]
    · exact (strict_axis _ _ _ (close j) (res j) h).le
  exact ⟨lt.le,fun h => False.elim (lt.ne h)⟩

def head (p n : Vec d) (c : ℤ) : Vec d := fun i => 4*c*p i+n i

def tail (p n : Vec d) (c : ℤ) : ℤ := 4*c*square p + 2*inner p n

def kernel (a b p n : Vec d) (c : ℤ) : ℤ :=
  tail p n c - 2*inner a (head p n c) + 4*(square a - square (b-a))*c

theorem kernel_eq (a b p n : Vec d) (c : ℤ) :
    kernel a b p n c =
      4*c*(square (p-a)-square (b-a)) + 2*inner (p-a) n := by
  simp only [kernel,tail,inner,head,square,Pi.sub_apply,mul_sum,←sum_sub_distrib,←sum_add_distrib,sum_mul]
  apply sum_congr rfl
  intro i _
  ring

@[simp] theorem square_zero : square (0:Vec d) = 0 := by
  simp [square]

@[simp] theorem inner_zero_left (u : Vec d) : inner 0 u = 0 := by
  simp [inner]

@[simp] theorem inner_zero_right (u : Vec d) : inner u 0 = 0 := by
  simp [inner]

theorem kernel_self (p n : Vec d) (c : ℤ) : kernel p p p n c=0 := by
  simp [kernel_eq]

theorem kernel_zero (a p : Vec d) (c : ℤ) : kernel a p p 0 c=0 := by
  simp [kernel_eq]

theorem kernel_step (a b p n m : Vec d) (c e : ℤ) (step : e=c+1) :
    kernel a b p m e - kernel a b p n c =
      4*(square (p-a)-square (b-a)) + 2*inner (p-a) (m-n) := by
  have ip : inner (p-a) (m-n) = inner (p-a) m - inner (p-a) n := by
    simp [inner,mul_sub,sum_sub_distrib]
  rw [kernel_eq,kernel_eq,ip,step]
  ring

theorem kernel_even (a p n m : Vec d) (c e : ℤ)
    (step : e=c+1) (hu : ∀ i, |m i - n i| ≤ 1) :
    0 ≤ kernel a a p m e - kernel a a p n c ∧
    (kernel a a p m e - kernel a a p n c = 0 → p=a) := by
  rw [kernel_step _ _ _ _ _ _ _ step,sub_self,square_zero,sub_zero]
  obtain ⟨le,eq⟩ := signed_steps (p-a) (m-n) hu
  exact ⟨le,fun h => sub_eq_zero.mp (eq h)⟩

theorem kernel_odd {q : ℕ} (a b p : Vec d) (c e : ℤ)
    (step : e=c+1) (close : ∀ i, 2*|b i-a i| < q)
    (res : ∀ i, (q:ℤ) ∣ p i-b i) :
    0 ≤ kernel a b p 0 e - kernel a b p 0 c ∧
    (kernel a b p 0 e - kernel a b p 0 c = 0 → p=b) := by
  rw [kernel_step _ _ _ _ _ _ _ step,sub_self,inner_zero_right]
  obtain ⟨le,eq⟩ := odd_step a b p close res
  exact ⟨by linarith,fun h => eq (by linarith)⟩
end TwoErasures
