import Sharp.Survivors

open Finset

namespace TwoErasures

namespace Census
open Deletion

variable {x y M k t b d q h w R : ℕ}

theorem bin_upper (p : x ≤ y) (t : ℕ) :
    y^t*y ≤ x^t*y + t*(y-x)*y^t := by
  induction t
  · simp
  rename_i t ih
  rw [pow_succ,pow_succ]
  have e : y=x+(y-x) := (Nat.add_sub_of_le p).symm
  have f := Nat.mul_le_mul_right y ih
  have g := Nat.mul_le_mul_right ((y-x)*y) (Nat.pow_le_pow_left p t)
  linarith only [f,g,congrArg (fun z => x^t*z*y) e]

theorem bin_lower (p : x ≤ y) (t : ℕ) :
    (x+t*(y-x))*x^t ≤ y^t*x := by
  induction t
  · simp
  rename_i t ih
  rw [pow_succ,pow_succ]
  have e : y=x+(y-x) := (Nat.add_sub_of_le p).symm
  have f := Nat.mul_le_mul_right x ih
  have g := Nat.mul_le_mul_right ((y-x)*x) (Nat.pow_le_pow_left p t)
  linarith only [f,g,congrArg (fun z => y^t*z*x) e]

theorem safe_loss (p : x ≤ y) (pos : 0 < y) (small : 2*t*(y-x) ≤ y) :
    y^t ≤ 2*x^t := by
  apply Nat.le_of_mul_le_mul_right _ pos
  linarith only [bin_upper p t,Nat.mul_le_mul_right (y^t) small]

theorem ratio_growth (p : x ≤ y) (pos : 0 < x)
    (hu : x*h ≤ 2*d*(x+b*(y-x))) (length : b*d ≤ t)
    (required : q*(2*d)^d ≤ h^d) : q*x^t ≤ y^t := by
  have a : h*x^b ≤ 2*d*y^b := by
    apply Nat.le_of_mul_le_mul_right _ pos
    linarith only [Nat.mul_le_mul_right (x^b) hu,Nat.mul_le_mul_left (2*d) (bin_lower p b)]
  have g := Nat.pow_le_pow_left a d
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul] at g
  by_cases zero : d=0
  · subst d
    simp at required
    simpa only [one_mul] using (Nat.mul_le_mul required (Nat.pow_le_pow_left p t))
  have step : q*x^(b*d) ≤ y^(b*d) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (2*d)^d by positivity)
    linarith only [g,Nat.mul_le_mul_right (x^(b*d)) required]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le length
  rw [pow_add,pow_add,←mul_assoc]
  exact Nat.mul_le_mul step (Nat.pow_le_pow_left p _)
#print axioms TwoErasures.Census.ratio_growth

theorem radius_test (kh : 8*h ≤ k) (p : 0 < h) (size : 2*k ≤ M)
    (dp : 0 < d) (dk : 2*d+2 ≤ k) (enough : q*(2*d)^d ≤ h^d) :
    ∃ r, 8*r ≤ M ∧ k*r ≤ M*h ∧ q*(M-2*r)^(k-1) ≤ M^(k-1) := by
  have kp : 0 < k := by omega
  let r := M*h/k
  have cut : k*r ≤ M*h := Nat.mul_div_le _ _
  have cap : 8*r ≤ M := by
    apply Nat.le_of_mul_le_mul_left _ kp
    linarith only [cut,Nat.mul_le_mul_left M kh]
  refine ⟨r,cap,cut,?_⟩
  let b := (k-1)/d
  have bd : b*d ≤ k-1 := Nat.div_mul_le_self _ _
  have low : k ≤ 2*d*b := by
    have c := Nat.lt_mul_div_succ (k-1) dp
    change k-1 < d*(b+1) at c
    rw [mul_add,mul_one] at c
    rw [mul_assoc]
    omega
  have large : M*h ≤ k*(2*r) := by
    have a := Nat.lt_mul_div_succ (M*h) kp
    change M*h < k*(r+1) at a
    have g := Nat.le_mul_of_pos_right M p
    linarith
  apply ratio_growth (Nat.sub_le _ _) (by omega) _ bd enough
  rw [show M-(M-2*r)=2*r by omega]
  have s := Nat.mul_le_mul_right (2*r) low
  have l := Nat.mul_le_mul_right h (Nat.sub_le M (2*r))
  linarith only [s,large,l,Nat.zero_le (2*d*(M-2*r))]

theorem lower_radius (p : 4 ≤ q) (size : 0 < M) (cut : q*(M-2*R)^t ≤ M^t) :
    M ≤ 4*t*R := by
  by_contra! h
  have twice : M^t ≤ 2*(M-2*R)^t :=
    safe_loss (Nat.sub_le _ _) size (by
      have u := Nat.mul_le_mul_left (2*t) (show M-(M-2*R) ≤ 2*R by omega)
      linarith)
  have pos : 0 < M^t := by positivity
  linarith only [twice,cut,pos,Nat.mul_le_mul_right ((M-2*R)^t) p]
#print axioms TwoErasures.Census.radius_test

theorem radius_exists (ph : 1024 ≤ h) (spread : h^4 ≤ k)
    (size : 8*k^2*(20*(w+1)) ≤ M) (dp : 0 < d) (dk : 2*d+2 ≤ k)
    (enough : k*h^8*(2*d)^d ≤ h^d) :
    ∃ R, Margin M k R h w := by
  have kp : 4 ≤ k := by omega
  have kh : 8*h ≤ k := by
    have := (Nat.pow_le_pow_right (by omega : 0 < h) (by decide : 2 ≤ 4)).trans spread
    nlinarith
  have p : 0 < h := by omega
  have wide : 160*k^2 ≤ M := by nlinarith [Nat.zero_le (k^2*w)]
  have huge : 256*k ≤ M := by nlinarith
  have pos : 0 < M := by omega
  let q := k*h^8
  have four : 4 ≤ q := kp.trans (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨r,cap,cut,hits⟩ := radius_test kh p (by omega : 2*k ≤ M) dp dk enough
  have ex : ∃ x, q*(M-2*x)^(k-1) ≤ M^(k-1) := ⟨r,hits⟩
  let R := Nat.find ex
  have hr : R ≤ r := Nat.find_min' ex hits
  have u : q*(M-2*R)^(k-1) ≤ M^(k-1) := Nat.find_spec ex
  have lo : M ≤ 4*k*R :=
    (lower_radius four pos u).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.sub_le _ _)))
  have mark : 64 ≤ R := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*k by omega)
    linarith
  have narrow : 8*R ≤ M := by omega
  have square : 5*M ≤ R^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 16*k^2 by positivity)
    linarith only [Nat.pow_le_pow_left lo 2,Nat.mul_le_mul_right M wide,Nat.zero_le (k^2*M)]
  refine ⟨R,kp,ph,spread,size,mark,narrow,square,
    (Nat.mul_le_mul_left k hr).trans cut,u,?_⟩
  have prev := Nat.find_min ex (show R-1 < R by omega)
  have better : M^(k-1) < q*(M-2*R+2)^(k-1) := by
    rw [←show M-2*(R-1)=M-2*R+2 by omega]
    exact lt_of_not_ge prev
  have close := safe_loss (by omega : M-2*R ≤ M-2*R+2) (by omega)
    (show 2*(k-1)*((M-2*R+2)-(M-2*R)) ≤ M-2*R+2 by rw [Nat.add_sub_cancel_left]; omega)
  apply better.le.trans
  exact (Nat.mul_le_mul_left q close).trans_eq (by unfold q; ring)
#print axioms TwoErasures.Census.radius_exists
end Census
end TwoErasures
