import Triad.Suffix

/-! Effective two-sided estimates for the balanced suffix probability.
The multinomial recurrence and the starting point for the block estimates
are adapted from Jay Pantone's Triad.Multinomial and Triad.Green (L-0047). -/
namespace Triad.Walk
noncomputable section
open Nat

def residual (n : ℕ) (d : Point) (a : Color) : ℤ :=
  n + d 0 + d 1 + d 2 - 3*d a

theorem residual_ok (n : ℕ) (d : Point) (a : Color) (h : returns n d ≠ 0) :
    ∃ k : ℕ, residual n d a = 3*k := by
  induction n generalizing d
  case zero =>
    have hz : Zero d := by
      by_contra x
      simp [returns,atZero,x] at h
    refine ⟨0, ?_⟩
    simp only [residual,hz 0 a,hz 1 a,hz 2 a]
    omega
  case succ n ih =>
    obtain ⟨c,q⟩ : ∃ c, returns n (Incr d c) ≠ 0 := by
      by_contra! p
      simp [returns,p] at h
    obtain ⟨k,r⟩ := ih (Incr d c) q
    have e : bit c 0 + bit c 1 + bit c 2 = 1 := (by decide : ∀ i : Color, bit i 0 + bit i 1 + bit i 2 = 1) c
    refine ⟨k + if c=a then 1 else 0,?_⟩
    unfold residual at *
    simp only [Incr] at r
    have ea : bit c a = if c=a then 1 else 0 := rfl
    split_ifs at ea ⊢ <;> omega

theorem exact_weight (n a b c : ℕ) (eq : a+b+c=n) : wt n a b c = returns n (target a b c) := by
  induction n generalizing a b c
  case zero =>
    obtain ⟨rfl,rfl,rfl⟩ : a=0 ∧ b=0 ∧ c=0 := by omega
    rw [returns,atZero,ite_eq_left (target_center 0)]
    norm_num [wt]
  case succ n ih =>
    have la : (a:ℝ) * wt (n+1) a b c = (n+1:ℝ)*returns n (Incr (target a b c) 0)/3 := by
      cases a
      case zero =>
        have z : returns n (Incr (target 0 b c) 0) = 0 := by
          by_contra x
          obtain ⟨j,q⟩ := residual_ok _ _ 0 x
          norm_num [residual,Incr,target,bit] at q
          omega
        simp [z]
      case succ a =>
        rw [Nat.cast_succ, wt_a, target_a]
        rw [ih a b c (by omega)]
    have lb : (b:ℝ) * wt (n+1) a b c = (n+1:ℝ)*returns n (Incr (target a b c) 1)/3 := by
      cases b
      case zero =>
        have z : returns n (Incr (target a 0 c) 1) = 0 := by
          by_contra x
          obtain ⟨j,q⟩ := residual_ok _ _ 1 x
          norm_num [residual,Incr,target,bit] at q
          omega
        simp [z]
      case succ b =>
        rw [Nat.cast_succ, wt_b, target_b]
        rw [ih a b c (by omega)]
    have lc : (c:ℝ) * wt (n+1) a b c = (n+1:ℝ)*returns n (Incr (target a b c) 2)/3 := by
      cases c
      case zero =>
        have z : returns n (Incr (target a b 0) 2) = 0 := by
          by_contra x
          obtain ⟨j,q⟩ := residual_ok _ _ 2 x
          norm_num [residual,Incr,target,bit] at q
          omega
        simp [z]
      case succ c =>
        rw [Nat.cast_succ, wt_c, target_c]
        rw [ih a b c (by omega)]
    have e : (a:ℝ)+b+c=n+1 := by exact_mod_cast eq
    apply mul_left_cancel₀ (show (n:ℝ)+1≠0 by positivity)
    rw [returns,avg]
    linarith only [la,lb,lc,congrArg (· * wt (n+1) a b c) e]

theorem congr_returns (n : ℕ) (p q : Point) (e : ∀ a b, p a-p b = q a-q b) :
    returns n p = returns n q := by
  cases n
  case zero => exact congr_visits 0 _ _ e
  case succ n =>
    have t := congr_visits (n+1) _ _ e
    rw [visits_succ,visits_succ,congr_visits n _ _ e] at t
    exact add_left_cancel t

def near (c : Color) : Point := fun a => -bit c a

def adjacent (j : ℕ) := wt (3*j+1) (j+1) j j

theorem center_exact (j : ℕ) : returns (3*j) 0 = central j := by
  unfold central
  rw [exact_weight _ _ _ _ (by omega)]
  exact congr_returns _ _ _ fun a b => by simp [target_center j a b]

theorem near_exact (j : ℕ) (c : Color) : returns (3*j+1) (near c) = adjacent j := by
  have eq (a : Color) : bit 0 a + bit 1 a + bit 2 a = 1 := (by decide : ∀ x : Color, bit 0 x + bit 1 x + bit 2 x = 1) a
  have e : c=0 ∨ c=1 ∨ c=2 := (by decide : ∀ x : Color, x=0 ∨ x=1 ∨ x=2) c
  rcases e with rfl|rfl|rfl
  · rw [adjacent,exact_weight _ _ _ _ (by omega)]
    apply congr_returns
    intro a b
    simp only [near,target,Nat.cast_succ]
    linarith only [congrArg (fun x : ℤ => (j:ℤ)*x) (eq a),congrArg (fun x : ℤ => (j:ℤ)*x) (eq b)]
  · have f : adjacent j = wt (3*j+1) j (j+1) j := by
      unfold adjacent wt
      ring
    rw [f,exact_weight _ _ _ _ (by omega)]
    apply congr_returns
    intro a b
    simp only [near,target,Nat.cast_succ]
    linarith only [congrArg (fun x : ℤ => (j:ℤ)*x) (eq a),congrArg (fun x : ℤ => (j:ℤ)*x) (eq b)]
  · have f : adjacent j = wt (3*j+1) j j (j+1) := by
      unfold adjacent wt
      ring
    rw [f,exact_weight _ _ _ _ (by omega)]
    apply congr_returns
    intro a b
    simp only [near,target,Nat.cast_succ]
    linarith only [congrArg (fun x : ℤ => (j:ℤ)*x) (eq a),congrArg (fun x : ℤ => (j:ℤ)*x) (eq b)]

theorem center_off {n : ℕ} (e : n%3≠0) : returns n 0 = 0 := by
  by_contra x
  obtain ⟨j,q⟩ := residual_ok _ _ 0 x
  simp only [residual,Pi.zero_apply] at q
  omega

theorem near_off {n : ℕ} (c : Color) (e : n%3≠1) : returns n (near c) = 0 := by
  by_contra x
  obtain ⟨j,q⟩ := residual_ok _ _ 0 x
  have t : bit c 0 + bit c 1 + bit c 2 = 1 := (by decide : ∀ i : Color, bit i 0 + bit i 1 + bit i 2 = 1) c
  simp only [residual,near] at q
  omega

theorem triple_zero (j : ℕ) :
    visits (3*(j+1)) 0 = visits (3*j) 0 + central (j+1) := by
  rw [show 3*(j+1)=3*j+2+1 by omega,visits_succ (3*j+2),visits_succ (3*j+1),visits_succ (3*j)]
  rw [center_off (n:=3*j+1) (by omega),center_off (n:=3*j+2) (by omega)]
  rw [show 3*j+2+1=3*(j+1) by omega,center_exact,add_zero,add_zero]

theorem triple_near (j : ℕ) (c : Color) :
    visits (3*(j+1)) (near c) = visits (3*j) (near c) + adjacent j := by
  rw [show 3*(j+1)=3*j+2+1 by omega,visits_succ (3*j+2),visits_succ (3*j+1),visits_succ (3*j)]
  rw [near_exact,near_off (n:=3*j+2) c (by omega),near_off (n:=3*j+2+1) c (by omega),add_zero,add_zero]

theorem adjacent_step (k : ℕ) :
    (3*k+3:ℝ) * adjacent k = (3*k+1:ℝ) * central k := by
  have t := wt_a (3*k) k k k
  push_cast at t
  unfold adjacent central
  linarith only [t]

theorem center_ratio (k : ℕ) : (9*(k+1:ℝ)^2) * central (k+1) =
      ((3*k+1:ℝ)*(3*k+2)) * central k := by
  unfold central wt
  rw [show 3*(k+1)=3*k+3 by omega,factorial_succ (3*k+2),factorial_succ (3*k+1),factorial_succ (3*k),factorial_succ k,pow_add]
  push_cast
  field_simp
  ring

theorem interleave (k : ℕ) : central (k+1) ≤ adjacent k ∧ adjacent k ≤ central k := by
  have c := center_ratio k
  have a := adjacent_step k
  constructor
  · apply le_of_mul_le_mul_left _ (show (0:ℝ)<9*(k+1:ℝ)^2 by positivity)
    linarith only [c,congrArg (fun x : ℝ => (3*k+2)*x) a,mul_pos (show (0:ℝ)<3*k+3 by positivity) (show 0 < adjacent k from wt_pos _ _ _ _)]
  · apply le_of_mul_le_mul_left _ (show (0:ℝ)<3*k+3 by positivity)
    linarith only [a,show 0 < central k from wt_pos _ _ _ _]

theorem central_ceiling (k : ℕ) : (3*k+1:ℝ) * central k ≤ 1 := by
  induction k
  case zero => norm_num [central,wt,factorial]
  case succ k ih =>
    rw [Nat.cast_succ]
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<9*(k+1:ℝ)^2 by positivity)
    have h := mul_le_mul_of_nonneg_left ih (show (0:ℝ)≤9*(k+1:ℝ)^2 by positivity)
    linarith only [h,congrArg (fun x : ℝ => (3*k+4)*x) (center_ratio k),mul_pos (show (0:ℝ)<3*k+1 by positivity) (show 0 < central k from wt_pos _ _ _ _)]

theorem gap_at (k : ℕ) (c : Color) (hk : 1 ≤ k) :
    2/3 + central k ≤ visits (3*k) 0 - visits (3*k) (near c) ∧
    visits (3*k) 0 - visits (3*k) (near c) ≤ 1 := by
  induction k,hk using Nat.le_induction
  case base =>
    have z : ¬ Zero (near c) := by
      intro p
      have q := p c (up c)
      norm_num [near] at q
    rw [triple_zero 0,triple_near 0 c]
    norm_num [visits,atZero,z,show Zero 0 from fun _ _ => rfl,adjacent,central,wt,factorial]
  case succ k _ ih =>
    rw [triple_zero,triple_near]
    constructor <;> linarith [(interleave k).1,(interleave k).2]

theorem half_block (k : ℕ) (hk : 1 ≤ k) :
    visits (3*(k+k)) 0 ≤ visits (3*k) 0 + 1/3 := by
  have b (i : ℕ) :
      3*(k:ℝ)*visits (3*(k+i)) 0 ≤ 3*(k:ℝ)*visits (3*k) 0 + i := by
    induction i
    case zero => simp
    case succ i ih =>
      rw [← Nat.add_assoc,triple_zero,Nat.cast_succ]
      have e : 3*(k:ℝ) ≤ 3*(↑(k+i+1):ℝ)+1 := by exact_mod_cast (show 3*k ≤ 3*(k+i+1)+1 by omega)
      linarith only [ih,central_ceiling (k+i+1),mul_le_mul_of_nonneg_right e (show 0 ≤ central (k+i+1) from (wt_pos _ _ _ _).le)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<3*k by positivity)
  linarith only [b k]

theorem ceiling (m : ℕ) : visits (3*2^m) 0 ≤ (4+(m:ℝ))/3 := by
  induction m
  case zero =>
    change visits (3*(0+1)) 0 ≤ _
    rw [triple_zero 0]
    norm_num [visits,central,wt,factorial,atZero,show Zero 0 from fun _ _ => rfl]
  case succ m ih =>
    rw [pow_succ,Nat.mul_two,Nat.cast_succ]
    linarith [half_block (2^m) (show 0<2^m by positivity)]

theorem horizon (n m : ℕ) (d : Point) :
    chance n d * visits m 0 ≤ visits (n+m) d := by
  induction n generalizing d
  case zero =>
    rw [zero_add,chance,atZero]
    split
    case isTrue h => rw [one_mul,at_zero _ h]
    rw [zero_mul]
    exact le_trans (show 0 ≤ visits 0 d from returns_nonneg 0 d) (visits_mono _ (Nat.zero_le _))
  case succ n ih =>
    by_cases h : Zero d
    · rw [at_zero _ h,chance,ite_eq_left h,one_mul]
      exact visits_mono 0 (by omega)
    rw [chance,ite_eq_right h,Nat.succ_add,visits,atZero,ite_eq_right h,zero_add]
    refine le_trans ?_ (avg_mono (f := fun c => chance n (Incr d c)*visits m 0) fun c => ih (Incr d c))
    unfold avg
    exact le_of_eq (by ring)

theorem chance_floor (t m : ℕ) (h : t ≤ 3*2^m) (c : Color) :
    1 ≤ (1 - chance t (near c)) * (4+(m:ℝ)) := by
  have p : 1 ≤ 2^m := Nat.one_le_pow m 2 (by decide)
  have f := (horizon t (3*2^m) (near c)).trans (visits_mono _ (show t+3*2^m ≤ 3*(2^m+2^m) by omega))
  have g := mul_le_mul_of_nonneg_left (ceiling m) (sub_nonneg.mpr (chance_le_one t (near c)))
  have u := (gap_at (2^m+2^m) c (by omega)).1
  have l : 0 ≤ central (2^m+2^m) := (wt_pos _ _ _ _).le
  linarith only [f,g,u,l,half_block (2^m) p]

theorem adjacent_telescope (k : ℕ) (hk : 1 ≤ k) :
    central k + 3*central (k+1) ≤ 4*adjacent k := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<9*(k+1:ℝ)^2 by positivity)
  have e : (0:ℝ) ≤ k-1 := by exact sub_nonneg.mpr (by exact_mod_cast hk)
  linarith only [center_ratio k,congrArg (fun x : ℝ => (3*k+3)*x) (adjacent_step k),mul_nonneg e (show 0 ≤ central k from (wt_pos _ _ _ _).le)]

theorem gap_sharp (k : ℕ) (c : Color) (hk : 1 ≤ k) :
    visits (3*k) 0 - visits (3*k) (near c) ≤ 5/6 + central k/4 := by
  induction k,hk using Nat.le_induction
  case base =>
    have z : ¬ Zero (near c) := by
      intro p
      have q := p c (up c)
      norm_num [near] at q
    rw [triple_zero 0,triple_near 0 c]
    norm_num [visits,atZero,z,show Zero 0 from fun _ _ => rfl,adjacent,central,wt,factorial]
  case succ k hk ih =>
    rw [triple_zero,triple_near]
    linarith only [ih,adjacent_telescope k hk]

theorem central_better (k : ℕ) (hk : 7 ≤ k) : (4:ℝ)/15 ≤ k * central k := by
  induction k,hk using Nat.le_induction
  case base => norm_num [central,wt,factorial]
  case succ n _ ih =>
    rw [Nat.cast_succ]
    exact ih.trans (central_step n)

theorem chord (k n : ℕ) (h : 7 ≤ n) :
    (48*(k:ℝ)-16*n) ≤ 135*k^2*central n := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  have e := mul_le_mul_of_nonneg_left (central_better n h) (show (0:ℝ)≤135*k^2 by positivity)
  linarith only [e,sq_nonneg (3*(k:ℝ)-2*n)]

theorem block_better (k : ℕ) (hk : 7 ≤ k) :
    visits (3*k) 0 + 1/6 ≤ visits (3*(k+k)) 0 := by
  have b (i : ℕ) : 135*(k:ℝ)^2*visits (3*k) 0 + (32*k-8)*i - 8*(i:ℝ)^2 ≤ 135*(k:ℝ)^2*visits (3*(k+i)) 0 := by
    induction i
    case zero => simp
    case succ i ih =>
      rw [← Nat.add_assoc,triple_zero,Nat.cast_succ]
      have l := chord k (k+i+1) (by omega)
      push_cast at l
      linarith only [l,ih]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<135*k^2 by positivity)
  have f : (7:ℝ) ≤ k := by exact_mod_cast hk
  linarith only [b k,mul_nonneg (show (0:ℝ) ≤ k-7 by linarith) (Nat.cast_nonneg (α:=ℝ) k),Nat.cast_nonneg (α:=ℝ) k]

theorem growth_better (m : ℕ) : (m:ℝ)/6 + 1/2 ≤ visits (3*2^m) 0 := by
  by_cases v : m ≤ 3
  · have l : (m:ℝ) ≤ 3 := by exact_mod_cast v
    linarith [zero_le_start (3*2^m)]
  have l : 3 ≤ m := by omega
  clear v
  induction m,l using Nat.le_induction
  case base => norm_num; linarith [zero_le_start 24]
  case succ m h ih =>
    have u := Nat.pow_le_pow_right (show 0<2 by decide) h
    have e := block_better (2^m) (by omega)
    rw [pow_succ,Nat.mul_two,Nat.cast_succ]
    linarith

theorem longer (n m : ℕ) (h : n ≤ m) (d : Point) :
    chance n d ≤ chance m d := by
  induction n generalizing m d
  case zero =>
    by_cases v : Zero d
    · cases m <;> simp [chance,atZero,v]
    rw [chance,atZero,ite_eq_right v]
    exact chance_nonneg _ _
  case succ n ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
    by_cases v : Zero d
    · simp [chance,v]
    simp only [chance,ite_eq_right v]
    exact avg_mono fun i => ih m (by omega) _

theorem chance_better (t m : ℕ) (h : 3*2^m ≤ t) (c : Color) :
    (1 - chance t (near c)) * m ≤ 5 := by
  let k := 2^m
  have p : 1 ≤ k := Nat.one_le_pow m 2 (by decide)
  have f := (first_hit (3*k) (near c)).trans (mul_le_mul_of_nonneg_right (longer _ _ h _) (le_trans zero_le_one (zero_le_start _)))
  have g := growth_better m
  have a : (0:ℝ) ≤ central k := (wt_pos _ _ _ _).le
  have e : (m:ℝ) ≤ k := by exact_mod_cast (show m ≤ 2^m from Nat.lt_two_pow_self.le)
  have b := mul_le_mul_of_nonneg_left (gap_sharp k c p) (Nat.cast_nonneg (α:=ℝ) m)
  have y := mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α:=ℝ) m)
  have d := central_ceiling k
  have z : visits (3*2^m) 0 = visits (3*k) 0 := rfl
  rw [z] at g
  apply le_of_mul_le_mul_right _ (show 0 < visits (3*k) 0 from lt_of_lt_of_le zero_lt_one (zero_le_start _))
  linarith only [b,d,y,mul_le_mul_of_nonneg_right e a,a,g]

end
end Triad.Walk

namespace Triad
open Walk

theorem missed_lower (t m : ℕ) (h : t ≤ 3*2^m) (c : Color) :
    3^t ≤ (missed t c).card * (4+m) := by
  have b : (3:ℝ)^t ≤ ((missed t c).card:ℝ) * (4+m) := by
    rw [missed_card,mul_right_comm]
    exact le_mul_of_one_le_left (by positivity) (chance_floor t m h c)
  exact_mod_cast b

theorem missed_upper (t m : ℕ) (h : 3*2^m ≤ t) (c : Color) :
    (missed t c).card * m ≤ 5 * 3^t := by
  have b : ((missed t c).card:ℝ) * m ≤ 5 * (3:ℝ)^t := by
    rw [missed_card,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (chance_better t m h c) (by positivity)
  exact_mod_cast b

end Triad

#print axioms Triad.missed_lower

#print axioms Triad.missed_upper
