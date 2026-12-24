import Triad.FiberBound

-- A reservoir of unused gaps cancels the Stirling penalty in the conditioning step.
namespace Barrier.Sampling.Reserve
noncomputable section
open Real Nat
open scoped Classical
variable {r : Rates} {g a b h n A B : ℕ}

def weight (r : Rates) (h a b : ℕ) :=
  ((h+a+b).factorial:ℝ) * (r.x^h*r.y^a*r.z^b) /
    ((h.factorial:ℝ)*a.factorial*b.factorial)

theorem weight_pos (r : Rates) (h a b : ℕ) : 0 ≤ weight r h a b := by
  have := r.inside
  have := r.outside
  have := r.stop
  unfold weight
  positivity

theorem step_x (r : Rates) (h a b : ℕ) :
    (↑(h+1+a+b):ℝ)*(r.x*weight r h a b) = (↑(h+1):ℝ)*weight r (h+1) a b := by
  unfold weight
  rw [show h+1+a+b=h+a+b+1 by omega, factorial_succ (h+a+b), factorial_succ h, pow_succ r.x]
  push_cast
  field_simp

theorem step_y (r : Rates) (h a b : ℕ) :
    (↑(h+(a+1)+b):ℝ)*(r.y*weight r h a b) = (↑(a+1):ℝ)*weight r h (a+1) b := by
  unfold weight
  rw [show h+(a+1)+b=h+a+b+1 by omega, factorial_succ (h+a+b), factorial_succ a, pow_succ r.y]
  push_cast
  field_simp

theorem step_z (r : Rates) (h a b : ℕ) :
    (↑(h+a+(b+1)):ℝ)*(r.z*weight r h a b) = (↑(b+1):ℝ)*weight r h a (b+1) := by
  unfold weight
  rw [show h+a+(b+1)=h+a+b+1 by omega, factorial_succ (h+a+b), factorial_succ b, pow_succ r.z]
  push_cast
  field_simp

theorem pascal (r : Rates) (h a b : ℕ) :
    r.x*weight r h a b +
      r.y*(if 0<a then weight r (h+1) (a-1) b else 0) +
      r.z*(if 0<b then weight r (h+1) a (b-1) else 0) =
    weight r (h+1) a b := by
  let N := h+1+a+b
  have p : 0<(N:ℝ) := by unfold N;positivity
  have l : (N:ℝ)*(r.y*(if 0<a then weight r (h+1) (a-1) b else 0)) = a*weight r (h+1) a b := by
    unfold N
    cases a
    · simp
    · rename_i u
      simpa only [ite_eq_left (Nat.succ_pos u),Nat.add_sub_cancel] using step_y r (h+1) u b
  have d : (N:ℝ)*(r.z*(if 0<b then weight r (h+1) a (b-1) else 0)) = b*weight r (h+1) a b := by
    unfold N
    cases b
    · simp
    · rename_i u
      simpa only [ite_eq_left (Nat.succ_pos u),Nat.add_sub_cancel] using step_z r (h+1) a u
  apply mul_left_cancel₀ p.ne'
  rw [mul_add,mul_add,l,d,show (N:ℝ)*(r.x*weight r h a b) = _ from step_x r h a b]
  unfold N
  push_cast
  ring

theorem tilt_factor (p : ℝ) (u : 0≤p) (m n : ℕ) :
    (n*p)^m ≤ (m:ℝ)^m * Real.exp (n*p-m) := by
  by_cases z : m=0
  · rw [z,Nat.cast_zero,pow_zero,pow_zero,one_mul,sub_zero]
    exact Real.one_le_exp (by positivity)
  have v : 0<(m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero z
  let w := n*p/m
  have t : w ≤ Real.exp (w-1) := by linarith [Real.add_one_le_exp (w-1)]
  have l : n*p = m*w := by unfold w; field_simp
  have e : (m:ℝ)*(w-1) = n*p-m := by rw [mul_sub,mul_one,←l]
  conv_lhs => rw [l,mul_pow]
  rw [←e,Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold w;positivity) t m) (by positivity)

theorem tilt (r : Rates) (s : h+a+b=n) :
    (n:ℝ)^n * (r.x^h*r.y^a*r.z^b) ≤ (h:ℝ)^h * a^a * b^b := by
  have xp := r.stop
  have yp := r.inside
  have zp := r.outside
  have eq : (n:ℝ)*r.x-h+(n*r.y-a)+(n*r.z-b)=0 := by
    have d : (h:ℝ)+a+b=n := by exact_mod_cast s
    rw [show (n:ℝ)*r.x-h+(n*r.y-a)+(n*r.z-b)=n*(r.x+r.y+r.z)-(h+a+b) by ring,r.total,d]
    ring
  have u := mul_le_mul (mul_le_mul (tilt_factor r.x xp.le h n) (tilt_factor r.y yp a n)
    (by positivity) (by positivity)) (tilt_factor r.z zp b n) (by positivity) (by positivity)
  calc
    _ = (n*r.x)^h * (n*r.y)^a * (n*r.z)^b := by
      conv_lhs => rw [←s,pow_add,pow_add]
      rw [s]
      ring
    _ ≤ _ := u
    _ = _ := by
      rw [mul_mul_mul_comm ((h:ℝ)^h) _ ((a:ℝ)^a),mul_mul_mul_comm _ _ ((b:ℝ)^b),←Real.exp_add,←Real.exp_add,eq,Real.exp_zero,mul_one]

def scale (a : ℕ) := √((a:ℝ)+1)

theorem scale_one (a : ℕ) : 1 ≤ scale a := by
  unfold scale
  exact Real.one_le_sqrt.mpr (by simp)

theorem scale_mono (e : a≤b) : scale a ≤ scale b := by
  unfold scale
  exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right e 1)

theorem scale_pos (a : ℕ) : 0 < scale a := lt_of_lt_of_le zero_lt_one (scale_one _)

theorem scale_sq (a : ℕ) : scale a * scale a = (a:ℝ)+1 := Real.mul_self_sqrt (by positivity)

theorem lower_scale (a : ℕ) :
    scale a * ((a:ℝ) / exp 1)^a ≤ 2*a.factorial := by
  by_cases z : a=0
  · norm_num [z,scale]
  have p : 1≤(a:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero z
  have q : scale a ≤ 2*√a := by
    have d := Real.sqrt_le_sqrt (show (a:ℝ)+1 ≤ 2^2*a by linarith)
    rwa [Real.sqrt_mul (by norm_num : (0:ℝ)≤2^2),Real.sqrt_sq (by norm_num : (0:ℝ)≤2)] at d
  exact (mul_le_mul_of_nonneg_right q (by positivity)).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (lower_stirling a) (by norm_num))

theorem numerator (r : Rates) (s : h+a+b=n) (p : 0<n) :
    (n.factorial:ℝ) * (r.x^h*r.y^a*r.z^b) ≤
      3 * √n * ((h:ℝ)/exp 1)^h * ((a:ℝ)/exp 1)^a * ((b:ℝ)/exp 1)^b := by
  have xp := r.stop
  have yp := r.inside
  have zp := r.outside
  calc
    _ ≤ 3 * √n * ((n:ℝ)/exp 1)^n * (r.x^h*r.y^a*r.z^b) :=
      mul_le_mul_of_nonneg_right (upper_stirling p le_rfl) (by positivity)
    _ = 3 * √n * ((n:ℝ)^n * (r.x^h*r.y^a*r.z^b) / exp 1^n) := by rw [div_pow];ring
    _ ≤ 3 * √n * ((h:ℝ)^h * a^a * b^b / exp 1^n) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (tilt r s) (by positivity)) (by positivity)
    _ = _ := by
      rw [div_pow,div_pow,div_pow,show exp 1^n=exp 1^h*exp 1^a*exp 1^b by rw [←pow_add,←pow_add,s]]
      ring

theorem weight_bound (r : Rates) (p : 0<h) (e : h+a+b≤16*h) :
    scale a * scale b * weight r h a b ≤ 48 := by
  let m := h+a+b
  let f (k : ℕ) := ((k:ℝ)/Real.exp 1)^k
  have l : √m ≤ 4*√h := by
    have d := Real.sqrt_le_sqrt (show (m:ℝ) ≤ 4^2*h by exact_mod_cast e)
    rwa [Real.sqrt_mul (by norm_num : (0:ℝ)≤4^2),Real.sqrt_sq (by norm_num : (0:ℝ)≤4)] at d
  have u := numerator (h:=h) (a:=a) (b:=b) r (show h+a+b=m from rfl) (by unfold m;omega)
  have st : 0 ≤ scale a * scale b := mul_nonneg (scale_pos _).le (scale_pos _).le
  unfold weight
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  calc
    _ ≤ scale a * scale b * (3 * √m * f h * f a * f b) := mul_le_mul_of_nonneg_left u st
    _ ≤ scale a * scale b * (3 * (4*√h) * f h * f a * f b) := by
      have pf (k) : 0 ≤ f k := by unfold f;positivity
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l (by norm_num)) (pf _))
          (pf _)) (pf _)) st
    _ = 12 * (√h * f h) * (scale a * f a) * (scale b * f b) := by ring
    _ ≤ 12 * (h.factorial:ℝ) * (2*a.factorial) * (2*b.factorial) := by
      have v : 0 ≤ scale a := (scale_pos _).le
      have w : 0 ≤ scale b := (scale_pos _).le
      unfold f
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (lower_stirling h)
        (by norm_num)) (lower_scale a) (by positivity) (by positivity))
        (lower_scale b) (by positivity) (by positivity)
    _ = _ := by ring

theorem promote {u v R H : ℝ} (p : a≤A) (bound : (A:ℝ)≤4*H)
    (link : H*u=((a:ℝ)+1)*v) (good : 0≤u) (next : 0≤v)
    (w : scale a*u≤R) (z : scale (a+1)*v≤R) :
    scale A*u≤5*R := by
  have wu : u ≤ scale A * R := by
    have c := (le_mul_of_one_le_left good (scale_one a)).trans w
    exact c.trans (le_mul_of_one_le_left (good.trans c) (scale_one _))
  have vv : ((a:ℝ)+1)*v ≤ scale A * R := by
    rw [←scale_sq,mul_assoc]
    have t : scale a * v ≤ R := (mul_le_mul_of_nonneg_right
      (scale_mono (Nat.le_succ a)) next).trans z
    exact mul_le_mul (scale_mono p) t (mul_nonneg (scale_pos _).le next) (scale_pos _).le
  apply le_of_mul_le_mul_left _ (scale_pos A)
  rw [←mul_assoc,scale_sq]
  have g := mul_le_mul_of_nonneg_right bound good
  linarith only [wu,vv,link,g]

theorem budget_axis {p : ℝ} (d : h≤k) (e : n≤4*h) (q : 0≤p) (u : n*p=(A:ℝ)) :
    (A:ℝ) ≤ 4*((k:ℝ)*p) := by
  rw [←u,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast e.trans (Nat.mul_le_mul_left _ d)) q

theorem upper_mass (r : Rates) (p : 0<h) (e : h+a+b+2≤16*h) (f : n≤4*h)
    (j : a ≤ A) (l : b ≤ B) (y : n*r.y=(A:ℝ)) (z : n*r.z=(B:ℝ)) :
    scale A * scale B * weight r h a b ≤ 1200 := by
  have axis (b' : ℕ) (u : b'≤b+1) : scale A * (scale b' * weight r h a b')≤240 := by
    have t : scale b' * weight r h a b' ≥ 0 := mul_nonneg (scale_pos _).le (weight_pos _ _ _ _)
    have w : scale b' * weight r h (a+1) b' ≥ 0 := mul_nonneg (scale_pos _).le (weight_pos _ _ _ _)
    have m := budget_axis (k:=h+(a+1)+b') (by omega) f r.inside y
    have c := step_y r h a b'
    have r0 := weight_bound (a:=a) (b:=b') r p (by omega)
    have r1 := weight_bound (a:=a+1) (b:=b') r p (by omega)
    rw [mul_assoc] at r0 r1
    have g : (↑(h+(a+1)+b'):ℝ)*r.y * (scale b' * weight r h a b') =
        ((a:ℝ)+1)*(scale b'*weight r h (a+1) b') := by
      rw [mul_left_comm _ (scale b'),mul_assoc (↑(h+(a+1)+b'):ℝ),c,Nat.cast_add,Nat.cast_one,mul_left_comm]
    exact (promote j m g t w r0 r1).trans (by norm_num)
  have f0 := axis b (by omega)
  have f1 := axis (b+1) le_rfl
  rw [mul_left_comm] at f0 f1
  have m := budget_axis (k:=h+a+(b+1)) (by omega) f r.outside z
  have c := step_z r h a b
  have g : (↑(h+a+(b+1)):ℝ)*r.z * (scale A * weight r h a b) =
      ((b:ℝ)+1)*(scale A*weight r h a (b+1)) := by
    rw [mul_left_comm _ (scale A),mul_assoc (↑(h+a+(b+1)):ℝ),c,Nat.cast_add,Nat.cast_one,mul_left_comm]
  rw [mul_assoc,mul_left_comm]
  exact (promote l m g (mul_nonneg (scale_pos _).le (weight_pos _ _ _ _))
    (mul_nonneg (scale_pos _).le (weight_pos _ _ _ _)) f0 f1).trans (by norm_num)

theorem upper_scale (a : ℕ) :
    (a.factorial:ℝ) ≤ 3 * scale a * ((a:ℝ) / exp 1)^a := by
  simpa only [scale,Nat.cast_add,Nat.cast_one] using upper_stirling (n:=a+1) (m:=a) (by omega) (by omega)

theorem sharp_penalty (p : 0<n) (t : g+A+b=n) :
    (g.factorial:ℝ) * A.factorial * b.factorial * (n:ℝ)^n ≤
      27 * scale A * scale b * (n.factorial:ℝ) * g^g * A^A * b^b := by
  let e := exp 1
  let u := √n
  have s := scale_pos A
  have t0 := scale_pos b
  have x : (g.factorial:ℝ)*A.factorial*b.factorial ≤
      (3*u*(g/e)^g)*(3*scale A*(A/e)^A)*(3*scale b*(b/e)^b) :=
    mul_le_mul (mul_le_mul (upper_stirling p (by omega)) (upper_scale A) (by positivity)
      (by positivity)) (upper_scale b) (by positivity) (by positivity)
  apply le_of_mul_le_mul_right _ (by positivity : 0<e^n)
  have r : u*((n:ℝ)^n) ≤ (n.factorial:ℝ)*e^n := by
    have d := lower_stirling n
    rw [div_pow,←mul_div_assoc] at d
    exact (div_le_iff₀ (by positivity)).mp d
  calc
    _ ≤ (3*u*(g/e)^g)*(3*scale A*(A/e)^A)*(3*scale b*(b/e)^b)*(n:ℝ)^n*e^n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right x (by positivity)) (by positivity)
    _ = 27*scale A*scale b*(u*(n:ℝ)^n)*g^g*A^A*b^b := by
      have z : e^n=e^g*e^A*e^b := by rw [←pow_add,←pow_add,t]
      have eq (k : ℕ) : ((k:ℝ)/e)^k*e^k = (k:ℝ)^k := by
        rw [←mul_pow,div_mul_cancel₀ _ (by positivity)]
      rw [z]
      calc
        _ = 27*scale A*scale b*(u*(n:ℝ)^n)*((g/e)^g*e^g)*((A/e)^A*e^A)*((b/e)^b*e^b) := by ring
        _ = _ := by rw [eq,eq,eq]
    _ ≤ 27*scale A*scale b*((n.factorial:ℝ)*e^n)*g^g*A^A*b^b := by
      gcongr
    _ = _ := by ring

end
end Barrier.Sampling.Reserve
