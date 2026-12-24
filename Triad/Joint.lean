-- Combines Jay Pantone's L-0047 and Jakub Halfar's L-0046. See NOTICE.
import Mosaic.Marker
import Sharp.ExplicitCompare
import Sharp.Slim

namespace Barrier.Effective
open SuperpermutationUpperBound
variable {n : ℕ}

def doubledCycle (x : List (Fin (n+1))) := (0::x)++(0::x)

theorem twice (n : ℕ) :
    HasSuperpermutationOfLengthAtMost (n+1) (2*(n+1).factorial) := by
  let t := (List.finRange n).map Fin.succ
  let w := t.permutations.map doubledCycle
  refine ⟨w.flatten,isSuperpermutation_flatten w ?_,?_⟩
  · intro p h
    have e : List.Perm p (0::t) := by
      simpa only [List.finRange_succ,t] using (isPermutation_iff_perm_finRange p).mp h
    obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp (e.mem_iff.mpr List.mem_cons_self)
    have c := (List.perm_middle.symm.trans e).cons_inv
    have z : b++a ∈ t.permutations := List.mem_permutations.mpr (List.perm_append_comm.trans c)
    refine ⟨doubledCycle (b++a),List.mem_map.mpr ⟨_,z,rfl⟩,0::b,a,?_⟩
    simp [doubledCycle,List.append_assoc]
  have u : t.length = n := by simp [t]
  have c : ∀ x∈w, x.length=2*(n+1) := by
    intro x h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    have k := (List.mem_permutations.mp hp).length_eq.trans u
    simp only [doubledCycle,List.length_append,List.length_cons,k]
    omega
  rw [each_length c,show w.length=n.factorial by rw [show w=t.permutations.map doubledCycle from rfl,
    List.length_map,List.length_permutations,u],Nat.factorial_succ]
  exact le_of_eq (by ring)

theorem recursive_cost (v : 5 ≤ n) {C : ℕ} (a : n^2 ≤ C) :
    HasSuperpermutationOfLengthAtMost n (Cost.envelope n C) := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+5 := ⟨n-5,by omega⟩
  have r := twice m
  have t := Marker.insert (n:=m+1) (by omega) r
  have f := Marker.insert (n:=m+2) (by omega) t
  have u := Marker.insert (n:=m+3) (by omega) f
  have w := Marker.insert (n:=m+4) (by omega) u
  have d : (m+2).factorial ≤ C * m.factorial := by
    rw [Nat.factorial_succ,Nat.factorial_succ,← mul_assoc]
    apply Nat.mul_le_mul_right
    apply le_trans _ a
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  change HasSuperpermutationOfLengthAtMost (m+5) ((m+5).factorial +
    ((m+4).factorial + ((m+3).factorial+((m+2).factorial+2*(m+1).factorial)))) at w
  apply weaken w
  unfold Cost.envelope Cost.firstThree
  simp only [show m+5-1=m+4 by omega,show m+5-2=m+3 by omega,
    show m+5-4=m+1 by omega,show m+5-5=m by omega]
  omega

theorem cycles (v : 5 ≤ n) :
    HasSuperpermutationOfLengthAtMost n (2*n.factorial) := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
  exact twice m

theorem cycle_cost (v : 5 ≤ n) :
    n.factorial ≤ n^5*(n-5).factorial := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+5 := ⟨n-5,by omega⟩
  simp only [Nat.factorial_succ,show m+5-5=m by omega]
  calc
    _ ≤ (m+5)*((m+5)*((m+5)*((m+5)*((m+5)*m.factorial)))) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega)
        (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega)))))
    _ = _ := by ring

end Barrier.Effective

namespace Barrier.Effective
noncomputable section
open Finset Filter Triad Sampling Lift Lift.Growth Lift.Wiring
open scoped Classical
set_option synthInstance.maxSize 4096

variable {k n j t D R S L Z T : ℕ} {q : ℝ}

theorem log_start (p : 0<k) (n0 : 3^k ≤ n) :
    8*Real.log n * (3:ℝ)^k ≤ (n:ℝ)*(9*k) := by
  have t : (3:ℝ)^k ≤ n := by exact_mod_cast n0
  have x : (0:ℝ)<n := by exact lt_of_lt_of_le (by positivity) t
  have y := Real.log_le_sub_one_of_pos (by positivity : 0<(n:ℝ)/3^k)
  rw [Real.log_div x.ne' (by positivity),Real.log_pow] at y
  have e := (le_div_iff₀ (by positivity : (0:ℝ)<3^k)).mp (le_sub_iff_add_le.mp y)
  have f : 8*Real.log 3 ≤ 9 := by
    have e := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<33/32)
    have h := Real.log_le_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ)≤(33/32)^36)
    rw [Real.log_pow] at h
    norm_num at h
    linarith
  have g : (1:ℝ)≤k := by exact_mod_cast p
  have q := mul_le_mul_of_nonneg_left f (by positivity : (0:ℝ) ≤ k)
  nlinarith only [mul_le_mul_of_nonneg_right q (by positivity : (0:ℝ) ≤ 3^k),e,
    mul_nonneg (sub_nonneg.mpr t) (show (0:ℝ)≤9*k-8 by linarith)]

theorem Rate.power (h : Rate q Z) (p : 0<k) (n0 : 3^k ≤ n)
    (bound : 48*(9*k)*Z ≤ 8*3^k) : (n:ℝ)^48*q^n ≤ 1 := by
  have t := log_start p n0
  have z : (0:ℝ)<Z := by exact_mod_cast h.positive
  have y : (0:ℝ)<n := by exact_mod_cast (lt_of_lt_of_le (Nat.pow_pos (by decide)) n0)
  have bd : (48:ℝ)*(9*k)*Z ≤ 8*3^k := by exact_mod_cast bound
  have lim : 48*Real.log n*Z≤n := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<3^k)
    nlinarith only [mul_le_mul_of_nonneg_right t (by positivity : (0:ℝ)≤48*Z),
      mul_le_mul_of_nonneg_left bd (by positivity : (0:ℝ)≤n)]
  rcases h.nonneg.eq_or_lt with e|e
  · rw [←e,zero_pow (by exact_mod_cast y.ne' : n≠0),mul_zero]
    norm_num
  apply (Real.log_le_log_iff (by positivity) (by norm_num)).mp
  rw [Real.log_one,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  apply nonpos_of_mul_nonpos_left _ z
  have l := Real.log_le_sub_one_of_pos e
  nlinarith only [lim,mul_le_mul_of_nonneg_right l (by positivity : (0:ℝ) ≤ n*Z),
    mul_le_mul_of_nonneg_left h.gap y.le]

set_option exponentiation.threshold 12000 in
theorem tight_windows (a : Accuracy 24 L t D) (b : L≤3^51)
    (l : (3^105)^21*3^197≤n^2) : ∃ T, WindowSize 24 L n T := by
  obtain ⟨T,u,r,eq,w⟩ := root_size (M:=3^105) (by decide) l
  have p : (32*L)^2*3^2 ≤ 3^7*T := by
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left 32 b) 2)).trans ?_
    exact (by decide : (32*3^51)^2*3^2≤3^7*3^105).trans (Nat.mul_le_mul_left _ u)
  refine ⟨T,by omega,u,a.dilute,p,r,eq,?_,?_⟩
  · have c : (n:ℝ)≤(T:ℝ)^12 := by exact_mod_cast w
    have f := pow_le_pow_left₀ (by positivity) c 4
    rw [←pow_mul] at f
    have price : 48*(9*105)*denom 24≤8*3^105 := by
      rw [denom,rent,heads_size,register]
      decide
    have y := (trial_rate 24).power (by decide : 0<105) u price
    exact (mul_le_mul_of_nonneg_right f (pow_nonneg (trial_rate 24).nonneg T)).trans y
  intro j z
  exact single_rate.quadratic (R:=7000) (by decide) (by decide) (by omega)

theorem tight_sufficient (a : Accuracy 24 L t D) (b : L≤3^51)
    (fine : 46≤D) (l : (3^105)^21*3^197≤k^2) :
    Assemble.Sufficient k (scoreLimit (262*3^116)) := by
  intro n v d e
  obtain ⟨T,w⟩ := tight_windows a b (n:=v.length) (e.symm ▸ l)
  obtain ⟨_,_,_,_,_,_,_,p⟩ := tracks_available a fine w d
  obtain ⟨_,_,_,_,_,_,s⟩ := p.samples
  exact s.report _ (plateau_price (trial_rate 24))

open SuperpermutationUpperBound

set_option exponentiation.threshold 12000 in
theorem tight_design (a : Accuracy 24 L t D) (b : L≤3^51)
    (fine : 46≤D) (l : 3^1201+45≤n) :
    HasSuperpermutationOfLengthAtMost n (Cost.envelope n (3^739)) := by
  have v : 45≤n := (Nat.le_add_left _ _).trans l
  obtain ⟨_,_,t⟩ := Assemble.core_data (n:=n) (by omega)
  have scale : 3^1201≤Assemble.core n := by omega
  have c : (3^105)^21*3^197≤(Assemble.core n)^2 := by
    refine le_trans ?_ (Nat.pow_le_pow_left scale 2)
    rw [←pow_mul,←pow_add,←pow_mul]
  exact relax (Assemble.endpoint v (tight_sufficient a b fine c))
    (by unfold Assemble.error Cost.budget Cost.allowance scoreLimit faultCap premium; decide)

end
end Barrier.Effective

namespace Barrier.Bridge
open SuperpermutationBounds SuperpermutationUpperBound
open TwoErasures TwoErasures.QuotientGrid
open Effective
set_option exponentiation.threshold 30000

variable {n d R S L t D : ℕ}

theorem from_upper {x : ℝ} {C : ℕ} (a : Upper n x)
    (v : 5 ≤ n) (p : 0 ≤ x) (q : x * n ≤ (C : ℝ)) :
    HasSuperpermutationOfLengthAtMost n (Cost.envelope n C) := by
  obtain ⟨w,c,f⟩ := a
  refine ⟨w,?_,?_⟩
  · intro l h
    obtain ⟨u,v,e⟩ := c l h.1 h.2
    exact ⟨u,v,e.symm⟩
  have g : (n-4).factorial = (n-4)*(n-5).factorial := by
    conv => lhs; rw [show n-4=n-5+1 by omega, Nat.factorial_succ]
    rw [show n-5+1=n-4 by omega]
  have h : x * ((n-4).factorial : ℝ) ≤ C * ((n-5).factorial : ℝ) := by
    rw [g, Nat.cast_mul, ←mul_assoc]
    have m : (↑(n-4 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 4
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left m p).trans q) (by positivity)
  have e : (w.length : ℝ) ≤ (Cost.envelope n C : ℝ) := by
    unfold Round4.Rate.baseline at f
    unfold Cost.envelope Cost.firstThree
    push_cast
    linarith only [f,h]
  exact_mod_cast e

variable {m j k : ℕ}

theorem cash_of_root (v : 5 ≤ n)
    (u : n ≤ 3^m) (_p : d ≤ D) (tax : 4*QuotientGrid.Flat.budget D ≤ 3^j) (pay : m+2*j ≤ k*2) :
    Flat.reducedDyadic d n * (n : ℝ) ≤ ((3^k:ℕ):ℝ) := by
  have monotone : QuotientGrid.Flat.budget d ≤ QuotientGrid.Flat.budget D := by
    exact le_rfl
  have f := (Nat.mul_le_mul_left 4 monotone).trans tax
  have a : (4*QuotientGrid.Flat.budget d)^2*n ≤ (3^k)^2 := by
    refine (Nat.mul_le_mul (Nat.pow_le_pow_left f _) u).trans ?_
    rw [←pow_mul,←pow_add,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have b : ((4:ℝ)*(QuotientGrid.Flat.budget d:ℝ))^2*n ≤ ((3^k:ℕ):ℝ)^2 := by exact_mod_cast a
  have h : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have c : (4:ℝ)*QuotientGrid.Flat.budget d*Real.sqrt n ≤ ((3^k:ℕ):ℝ) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rwa [mul_pow,Real.sq_sqrt h.le]
  unfold Flat.reducedDyadic
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  simpa only [mul_assoc,←pow_two,Real.sq_sqrt h.le] using
    (mul_le_mul_of_nonneg_right c (Real.sqrt_nonneg (n:ℝ)))

theorem bridge_start (v : 648^54 ≤ n) (top : n ≤ 3^1330) :
    ∃ d, Flat.RangeFit d n ∧ d ≤ 45 := by
  rcases le_or_gt (2^729) n with h|h
  · have g := dim_start h
    refine ⟨_,Flat.RangeFit.of_band g.band,?_⟩
    by_contra! p
    have low : 2^(46*46) ≤ n := by
      refine le_trans ?_ g.lo
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul p p)
    exact (by decide : ¬2^(46*46) ≤ 3^1330) (low.trans top)
  refine ⟨27,⟨by decide,v,h.trans_le ?_⟩,by decide⟩
  exact Nat.pow_le_pow_right (by decide) (by decide)

theorem bounded (a : 5 ≤ n) (low : 648^54 ≤ n)
    (u : n ≤ 3^m) (bound : m ≤ 1330)
    (tax : 4*QuotientGrid.Flat.budget 45 ≤ 3^j) (pay : m+2*j ≤ k*2) :
    SuperpermutationUpperBound.HasSuperpermutationOfLengthAtMost n (Barrier.Cost.envelope n (3^k)) := by
  have top := u.trans (Nat.pow_le_pow_right (by decide : 0<3) bound)
  obtain ⟨d,g,cap⟩ := bridge_start low top
  exact Barrier.Bridge.from_upper (Flat.regionalUpper g cap) a (by unfold Flat.reducedDyadic;positivity)
    (cash_of_root a u cap tax pay)

theorem tiny_case (v : 5 ≤ n) (small : n < 648^54) (wide : 637 ≤ k) :
    HasSuperpermutationOfLengthAtMost n (Cost.envelope n (3^k)) := by
  have f := Nat.pow_le_pow_left small.le 2
  have a : n^2 ≤ 3^k :=
    f.trans ((by decide : (648^54)^2 ≤ 3^637).trans (Nat.pow_le_pow_right (by decide) wide))
  exact Barrier.Effective.recursive_cost v a

theorem either_track {u : ℕ} (v : 5 ≤ n) (p : 45 ≤ 3^u)
    (wide : 637 ≤ k)
    (big : u+1 ≤ 1330) (tax : 4*QuotientGrid.Flat.budget 45 ≤ 3^j)
    (pay : u+1+2*j ≤ k*2)
    (des : 3^u+45 ≤ n →
      HasSuperpermutationOfLengthAtMost n (Cost.envelope n (3^k))) :
    HasSuperpermutationOfLengthAtMost n (Cost.envelope n (3^k)) := by
  rcases le_or_gt (3^u+45) n with r|r
  · exact des r
  rcases le_or_gt (648^54) n with h|h
  · have t : n ≤ 3^(u+1) := by
      rw [pow_succ]
      omega
    exact bounded v h t big tax pay
  exact tiny_case v h wide

-- Use the full Flat.reducedDyadic estimate up to the exact launch threshold.
theorem scheduled (a : Sampling.Accuracy 24 L t 46) (b : L≤3^51) (v : 5 ≤ n) :
    HasSuperpermutationOfLengthAtMost n (Cost.envelope n (3^739)) := by
  exact either_track (u:=1201) (j:=138) v
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (fun h =>
      relax (tight_design a b le_rfl h) (by decide))

theorem large_clock_bound :
  ∀ n : Nat, 3^1201+45 ≤ n →
    ∃ w : Almanac.Word n, Almanac.IsSuperpermutation n w ∧
      w.length ≤ Almanac.fact n + Almanac.fact (n-1) + Almanac.fact (n-2) +
        2 * Almanac.fact (n-4) + 3^739 * Almanac.fact (n-5) := by
  intro n v
  obtain ⟨L,t,a,b⟩ := finite_accuracy
  obtain ⟨w,p,u⟩ := tight_design a b le_rfl v
  simp only [judge_fact]
  refine ⟨w,fun x a b => ?_,u⟩
  exact p x ⟨b,a⟩

theorem single_exponential :
  ∀ n : Nat, 5 ≤ n →
    ∃ w : Almanac.Word n, Almanac.IsSuperpermutation n w ∧
      w.length ≤ Almanac.fact n + Almanac.fact (n-1) + Almanac.fact (n-2) +
        2 * Almanac.fact (n-4) + 3^739 * Almanac.fact (n-5) := by
  intro n v
  obtain ⟨L,t,a,b⟩ := finite_accuracy
  obtain ⟨w,p,u⟩ := scheduled a b v
  simp only [judge_fact]
  refine ⟨w,fun x a b => ?_,u⟩
  exact p x ⟨b,a⟩

end Barrier.Bridge
