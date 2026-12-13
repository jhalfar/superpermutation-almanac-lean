import Sharp.Block
import Quantitative.CountingRatios

open CoefficientTwoPrecision StageState SourceUniverse
open Round4.Rate

namespace TwoErasures

variable {M k R A b n L D : ℕ}

def Supply (M k A : ℕ) : Prop :=
  ∃ (R : ℕ) (T : Finset (Seed k)), Family M k R T ∧ 4*M^(k-1) ≤ A*k*T.card

theorem universe_small (p : 0 < M) (small : (k+1)^2 ≤ M) :
    risingCount M (k+1) ≤ 2*M^(k+1) := by
  have a := (CountingRatios.rising_bounds M (k+1) p small).2
  have b : ((↑(k+1 : ℕ) : ℚ)^2 / M) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast small)
  have c := a.trans (show (1:ℚ)+_ ≤ 2 by linarith)
  exact_mod_cast (div_le_iff₀ (by positivity)).mp c

theorem enough (hk : 4 ≤ k) (hm : (k+1)^2 ≤ M) {t : ℕ} (a : 4*M^(k-1) ≤ A*k*t) :
    risingCount M (k+1) ≤ A*(t*mass M k) := by
  have p : 0 < M := by nlinarith
  have q : 2*M^(k+1) = 2*M^(k-1)*M^2 := by rw [mul_assoc,←pow_add,show k-1+2=k+1 by omega]
  apply (universe_small p hm).trans
  rw [q]
  have h : 2*M^(k-1) ≤ A*t*(k-1) := by
    have g := Nat.mul_le_mul_left (A*t) (show k ≤ 2*(k-1) by omega)
    nlinarith
  apply (Nat.mul_le_mul_right _ h).trans
  unfold mass
  nlinarith [Nat.zero_le (A*t*M*(k*(k+1)+1))]

theorem charge_price (hk : 4 ≤ k) (hm : (k+1)^2 ≤ M) :
    M*k*(2*k*M+2*(2*k^2)) ≤ (2*k+8)*mass M k := by
  have h : 4*k^3 ≤ 4*k*M := by nlinarith [Nat.mul_le_mul_left k hm]
  have h' : (4*k+8)*M ≤ 6*k*M := by nlinarith
  unfold mass
  have u := Nat.sub_add_cancel (show 1 ≤ k by omega)
  calc
    _ = M*(2*k^2*M+4*k^3) := by ring
    _ ≤ M*((2*k+8)*((k-1)*M)) := by
      apply Nat.mul_le_mul_left
      nlinarith [congrArg (fun x => (2*k+8)*x*M) u]
    _ ≤ _ := by
      rw [←mul_assoc,mul_comm M, mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
#print axioms TwoErasures.charge_price

theorem Supply.pick (s : Supply M k A) (hk : 4 ≤ k) (hm : (k+1)^2 ≤ M)
    (div : k+1 ∣ M) (S : BuiltStage M) :
    ∃ B : Block S (k+1), risingCount M (k+1) ≤ A*B.sourceRows ∧
      M*k*(B.sourceCharge+2*B.advancedCircles) ≤ (2*k+8)*B.sourceRows := by
  obtain ⟨R,T,f,size⟩ := s
  have p : 2*k ≤ M := by nlinarith
  obtain ⟨B,massEq,charge,cost⟩ := f.block hk p div S
  refine ⟨B,by rw [massEq]; exact enough hk hm size,?_⟩
  rw [massEq,charge]
  have h := Nat.mul_le_mul_left T.card (charge_price hk hm)
  nlinarith [Nat.mul_le_mul_left (2*M*k) cost]

def decay (A : ℕ) : ℚ := 1-1/(A:ℚ)

theorem decay_pos (p : 0 < A) : 0 ≤ decay A := by
  exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast p))

def Reserve (L k : ℕ) (S : BuiltStage M) : Prop :=
  (L:ℚ)*k*(S.X+S.zmass) ≤ (2*k+8)*(1-S.p)

theorem Supply.step (s : Supply M k A) (hk : 4 ≤ k) (hm : (k+1)^2 ≤ M)
    (div : k+1 ∣ M) (p : 0 < A) (lo : L ≤ M) (S : BuiltStage M) (ok : Reserve L k S) :
    ∃ T : BuiltStage (M+(k+1)), T.p ≤ S.p*decay A ∧ Reserve L k T := by
  obtain ⟨B,massEq,cost⟩ := s.pick hk hm div S
  have u := risingCount_pos M (k+1) (by nlinarith)
  have price := (Nat.mul_le_mul_right (B.sourceCharge+2*B.advancedCircles)
    (Nat.mul_le_mul_right k lo)).trans cost
  refine ⟨advance S (by omega : 0 < k+1) B,?_,?_⟩
  · rw [advance_p]
    apply mul_le_mul_of_nonneg_left _ S.p_nonneg
    apply sub_le_sub_left
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact_mod_cast massEq
  unfold Reserve at *
  rw [advance_p,advance_X,advance_zmass]
  have z : (L:ℚ)*k*(B.sourceCharge+2*(B.advancedCircles:ℚ)) ≤ (2*k+8)*B.sourceRows := by
    exact_mod_cast price
  have add := mul_le_mul_of_nonneg_left z
    (div_nonneg S.p_nonneg (by positivity : 0 ≤ (risingCount M (k+1):ℚ)))
  simp only [div_eq_mul_inv] at add ⊢
  linarith only [add,ok]
#print axioms TwoErasures.Supply.step

theorem enough_steps (p : 0 < A) (small : n^2 ≤ 2^b) :
    (n:ℚ)^2*decay A^(A*b) ≤ 1 := by
  have a := decay_pos p
  have h : (2:ℚ) ≤ (1+1/(A:ℚ))^A := by
    have e := one_add_mul_le_pow (a:=1/(A:ℚ)) (by linarith [show (0:ℚ) ≤ 1/A by positivity]) A
    rwa [mul_one_div,div_self (by positivity),one_add_one_eq_two] at e
  have q : (2:ℚ)*decay A^A ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right h (pow_nonneg a A)).trans
    rw [←mul_pow]
    apply pow_le_one₀ (by exact mul_nonneg (by positivity) a)
    unfold decay
    nlinarith [sq_nonneg (1/(A:ℚ))]
  have z : (n:ℚ)^2 ≤ 2^b := by exact_mod_cast small
  apply (mul_le_mul_of_nonneg_right z (pow_nonneg a _)).trans
  rw [pow_mul,←mul_pow]
  exact pow_le_one₀ (by positivity) q

theorem march (hk : 4 ≤ k) (hm : (k+1)^2 ≤ L) (div : k+1 ∣ L) (p : 0 < A)
    (s : ∀ M, L ≤ M → M ≤ n → k+1 ∣ M → Supply M k A)
    (j : ℕ) (bound : L+(k+1)*j ≤ n) :
    ∃ S : BuiltStage (L+(k+1)*j), S.p ≤ decay A^j ∧ Reserve L k S := by
  induction j
  · obtain ⟨S,u,v,w⟩ := initial L (by nlinarith)
    simp only [pow_zero]
    exact ⟨S,u.le,by simp [Reserve,u,v,w]⟩
  rename_i j ih
  rw [Nat.mul_succ,←Nat.add_assoc] at bound ⊢
  obtain ⟨S,e,g⟩ := ih (by omega)
  have h := dvd_add div (dvd_mul_right (k+1) j)
  obtain ⟨T,a,t⟩ := (s _ (by omega) (by omega) h).step hk (by omega) h p (by omega) S g
  rw [pow_succ]
  exact ⟨T,a.trans (mul_le_mul_of_nonneg_right e (decay_pos p)),t⟩
#print axioms TwoErasures.march

theorem finish_cost {n k D L X t : ℚ} (p : 0 < L) (d : 2 ≤ D) (small : D ≤ k)
    (wide : k ≤ n) (half : n ≤ 2*L) (left : D*(n-L) ≤ n)
    (cost : L*k*X ≤ (2*k+8)*(1-t)) (rem : n^2*t ≤ 1) (t0 : 0 ≤ t) :
    n*X+2*n*t ≤ 2+24/D := by
  have dp : 0 < D := by linarith
  have kp : 0 < k := by linarith
  have np : 0 < n := by linarith
  have pay : L*D*X ≤ 2*D+8 := by
    apply le_of_mul_le_mul_left _ kp
    have c := mul_le_mul_of_nonneg_left cost dp.le
    nlinarith only [c,small,show 0 ≤ D*((2*k+8)*t) by positivity]
  have width : n*D ≤ L*(D+2) := by linarith
  have u : D*(n*X) ≤ 2*D+20 := by
    apply le_of_mul_le_mul_left _ (mul_pos p dp)
    have h := mul_le_mul_of_nonneg_left pay (mul_pos np dp).le
    have h' := mul_le_mul_of_nonneg_right width (show 0 ≤ 2*D+8 by positivity)
    linarith only [h,h',mul_le_mul_of_nonneg_left d p.le]
  have v := mul_le_mul_of_nonneg_right (small.trans wide) (show 0 ≤ n*t by positivity)
  rw [←sub_le_iff_le_add',le_div_iff₀ dp]
  linarith only [u,v,rem]

theorem padded (hk : 4 ≤ k) (hm : (k+1)^2 ≤ L) (div : k+1 ∣ L) (p : 0 < A)
    (s : ∀ M, L ≤ M → M ≤ n → k+1 ∣ M → Supply M k A)
    (bound : L+(k+1)*(A*b)+3 ≤ n) (small : n^2 ≤ 2^b) :
    ∃ S : BuiltStage (n-3), (n:ℚ)^2*S.p ≤ 1 ∧ Reserve L k S := by
  obtain ⟨S,h,t⟩ := march hk hm div p s (A*b) (by omega)
  obtain ⟨T,u,v,w⟩ := empty_to S (n-3-(L+(k+1)*(A*b)))
  refine ⟨T.reindex (show L+(k+1)*(A*b)+(n-3-(L+(k+1)*(A*b)))=n-3 by omega),?_,?_⟩
  · rw [BuiltStage.reindex_p,u]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (enough_steps p small)
  unfold Reserve at *
  rwa [BuiltStage.reindex_p,BuiltStage.reindex_X,BuiltStage.reindex_zmass,u,v,w]
#print axioms TwoErasures.padded

def Upper (n : ℕ) (x : ℝ) : Prop :=
  ∃ w : List (Fin n), SuperpermutationBounds.Covers w ∧
    (w.length : ℝ) ≤ baseline n+(2+x)*(n-4).factorial

theorem from_stage {j : ℕ} (S : BuiltStage j) (size : j+3=n)
    (price : (n:ℚ)*(S.X+S.zmass)+2*n*S.p ≤ 2+24/D) : Upper n (24/D) := by
  subst n
  obtain ⟨w,covers,l⟩ := joined_endpoint S
  refine ⟨w,covers,l.trans ?_⟩
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [←mul_add]
  have r := (Rat.cast_le (K:=ℝ)).mpr price
  push_cast at r ⊢
  exact r

theorem assemble_upper (hk : 4 ≤ k) (hm : 2*(k+1)^2 ≤ n) (p : 0 < A)
    (dp : 2 ≤ D) (dk : D ≤ k) (width : D*((k+1)*(A*b+1)+3) ≤ n) (small : n^2 ≤ 2^b)
    (s : ∀ M, n ≤ 2*M → M ≤ n → k+1 ∣ M → Supply M k A) : Upper n (24/D) := by
  let w := (k+1)*(A*b)
  let u := n-3-w
  let L := u-u%(k+1)
  have div : k+1 ∣ L := Nat.dvd_sub_mod u
  have rwid : (k+1)*(A*b+1)=w+(k+1) := Nat.mul_succ _ _
  rw [rwid] at width
  have sha := (Nat.mul_le_mul_right _ dp).trans width
  have mod := Nat.mod_lt u (show 0 < k+1 by omega)
  have close : n ≤ L+(w+(k+1)+3) := by unfold L; unfold u at *; omega
  have half : n ≤ 2*L := by omega
  have dl : D*(n-L) ≤ n := (Nat.mul_le_mul_left D (by omega)).trans width
  have bound : L+(k+1)*(A*b)+3 ≤ n := by change L+w+3 ≤ n; unfold L u; omega
  have hL : (k+1)^2 ≤ L := by omega
  obtain ⟨S,h,t⟩ := padded hk hL div p (fun M l => s M (by omega)) bound small
  have pl : 0 < L := by nlinarith
  have big : k ≤ n := by nlinarith
  have dn : L ≤ n := by omega
  apply from_stage S (by omega)
  apply finish_cost (L:=(L:ℚ)) (k:=(k:ℚ)) _ _ _ _ _ _ t h S.p_nonneg
  all_goals first | exact_mod_cast pl | exact_mod_cast dp | exact_mod_cast dk | exact_mod_cast big |
    exact_mod_cast half | (rw [←Nat.cast_sub dn]; exact_mod_cast dl)
#print axioms TwoErasures.assemble_upper
end TwoErasures
