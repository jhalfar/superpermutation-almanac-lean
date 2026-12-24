-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.Deviations
import Triad.Replicas

/-! Tapes of reflected digits, which are the actual inputs of
the chronological matching test in chronological orientation. -/
namespace Barrier.Sampling
noncomputable section
open Finset
open scoped Classical
open Triad Lift Triad.Cylinder.Banks
variable {g s t : ℕ} {U α : Type}
open Timeline.Job
variable {P : Plot U g s t} {z : Box} {u : U} {l : Block s} {c : Color}
  {X : Field g s} {k : ℕ} {r : Rates} {μ : Lottery (Field g s)}

def batch (P : Plot U g s t) (z : Box) (u : U) (l : Block s) (j : Fin t) :=
  P.raw (z,u,l,j)

def roll (P : Plot U g s t) (z : Box) (u : U) (l : Block s) :=
  univ.biUnion (batch P z u l)

def strip (P : Plot U g s t) (z : Box) (u : U) (l : Block s) (b : Fin 27) :=
  univ.biUnion (fun j => batch P z u l (pin b j))

def slot (P : Plot U g s t) (z : Box) (u : U) (l : Block s) (b : Fin 27) (strict : Bool)
    (w : Tape (t/27)) (j : Fin (t/27)) :=
  mark (decide (strict=true ∧ j ∈ Cylinder.watch w)) (batch P z u l (pin b j)) l (opp (w j))

def prints (P : Plot U g s t) (z : Box) (u : U) (l : Block s) (b : Fin 27) (strict : Bool)
    (w : Tape (t/27)) (X : Field g s) :=
  ∀ j∈univ, slot P z u l b strict w j X

theorem slot_depends (P : Plot U g s t) (z : Box) (u : U) (l : Block s) (b : Fin 27)
    (strict : Bool) (w : Tape (t/27)) (j : Fin (t/27)) :
    Uses (batch P z u l (pin b j)) (slot P z u l b strict w j) := mark.depends _ _ _ _

theorem prints.single {w v : Tape (t/27)} {b : Fin 27} {d : Bool}
    (a : prints P z u l b d w X) (p : prints P z u l b d v X) : w=v := by
  funext j
  have e := mark.single (a j (mem_univ _)) (p j (mem_univ _))
  simpa only [opp_opp] using congrArg opp e

def safeCopy (P : Plot U g s t) (z : Box) (u : U) (l : Block s) (b : Fin 27) (X : Field g s) :=
  ∃ w, prints P z u l b true w X

def liveCopy (P : Plot U g s t) (z : Box) (u : U) (l : Block s) (c : Color)
    (b : Fin 27) (X : Field g s) :=
  ∃ w, w∉Cylinder.loss (t/27) (opp c) ∧ prints P z u l b false w X

def filled (P : Plot U g s t) (z : Box) (u : U) (l : Block s) (b : Fin 27) (X : Field g s) :=
  ∃ w, prints P z u l b false w X

-- All copies must be readable. Only copies through a clear one can be chosen.
def struck (P : Plot U g s t) (z : Box) (u : U) (l : Block s) (c : Color) (X : Field g s) :=
  t=27*(t/27) ∧ (∀ b, filled P z u l b X) ∧
    ∃ b, safeCopy P z u l b X ∧ ∀ j ≤ b, liveCopy P z u l c j X

theorem batch_unique {j b : Fin t} {a : Fin g}
    (h : a∈batch P z u l j) (e : a∈batch P z u l b) : j=b :=
  congrArg (fun q => q.2.2.2) (P.disjoint _ _ _ h e)

theorem roll_unique {w : Box} {v : U} {m : Block s} {a : Fin g}
    (h : a∈roll P z u l) (e : a∈roll P w v m) : z=w ∧ u=v ∧ l.level=m.level := by
  obtain ⟨i,_,b⟩ := mem_biUnion.mp h
  obtain ⟨j,_,d⟩ := mem_biUnion.mp e
  have y := P.disjoint (z,u,l,i) (w,v,m,j) _ b d
  simp only [footprint,Prod.mk.injEq] at y
  exact ⟨y.1,y.2.1,Triad.key_injective 0 y.2.2.1⟩

theorem strip_uses (P : Plot U g s t) (z : Box) (u : U) (l : Block s) (b : Fin 27) :
    Uses (strip P z u l b) (safeCopy P z u l b) := by
  intro x y e
  unfold safeCopy prints
  have h (w : Tape (t/27)) (j : Fin (t/27)) := slot_depends P z u l b true w j x y
    (fun _ t => e _ (mem_biUnion.mpr ⟨j,mem_univ _,t⟩))
  simp_rw [h]

theorem live_uses (P : Plot U g s t) (z : Box) (u : U) (l : Block s) (c : Color) (b : Fin 27) :
    Uses (strip P z u l b) (liveCopy P z u l c b) := by
  intro x y e
  unfold liveCopy prints
  have h (w : Tape (t/27)) (j : Fin (t/27)) := slot_depends P z u l b false w j x y
    (fun _ t => e _ (mem_biUnion.mpr ⟨j,mem_univ _,t⟩))
  simp_rw [h]

theorem strip_apart (P : Plot U g s t) (z : Box) (u : U) (l : Block s) :
    (↑(univ : Finset (Fin 27)) : Set (Fin 27)).PairwiseDisjoint (strip P z u l) := by
  intro a _ b _ e
  apply disjoint_left.mpr
  intro j u v
  obtain ⟨x,_,m⟩ := mem_biUnion.mp u
  obtain ⟨y,_,n⟩ := mem_biUnion.mp v
  exact e (pins (batch_unique m n)).1

theorem struck_depends (P : Plot U g s t) (z : Box) (u : U) (l : Block s) (c : Color) :
    Uses (roll P z u l) (struck P z u l c) := by
  intro x y e
  unfold struck filled safeCopy liveCopy prints
  have h (b : Fin 27) (d : Bool) (w : Tape (t/27)) (j : Fin (t/27)) :=
    slot_depends P z u l b d w j x y (fun _ q => e _ (mem_biUnion.mpr ⟨_,mem_univ _,q⟩))
  simp_rw [h]

theorem prod_loss {ι : Type} (S : Finset ι) (f b : ι → ℝ)
    (pos : ∀ i, 0 ≤ f i) (err : ∀ i, 0 ≤ b i) (h : ∀ i, 1-f i ≤ b i) :
    1-∏ i ∈ S, f i ≤ ∑ i ∈ S, b i := by
  induction S using Finset.induction_on
  · simp
  rename_i i S out ih
  rw [prod_insert out,sum_insert out]
  have n := pos i
  have e := err i
  have u := sum_nonneg (s:=S) (fun j _ => err j)
  by_cases q : f i≤1
  · have a := mul_le_mul_of_nonneg_left ih n
    have d := mul_le_mul_of_nonneg_right q u
    linarith only [a,d,h i]
  have a := mul_le_mul_of_nonneg_right (le_of_not_ge q)
    (prod_nonneg (s:=S) (fun j _ => pos j))
  linarith only [a,e,ih]

theorem sum_good {ι : Type} [Fintype ι] [DecidableEq ι] (ν d : ℝ) (lost : Finset ι)
    (f : ι → ℝ) (count : (Fintype.card ι:ℝ)=ν) (ok : 0<ν)
    (err : 0≤d) (h : ∀ i, 1-d ≤ ν*f i) :
    1-∑ i ∈ univ \ lost, f i ≤ d+lost.card*(1/ν) := by
  let G := univ \ lost
  have e : (G.card:ℝ)+lost.card=ν := by
    rw [←count]
    exact_mod_cast (card_sdiff_add_card_eq_card (subset_univ lost)).trans card_univ
  have a := sum_le_sum (s:=G) (fun i _ => h i)
  rw [sum_const,nsmul_eq_mul,←mul_sum] at a
  have b := mul_le_mul_of_nonneg_right
    (show (G.card:ℝ)≤ν by rw [←e]; simp) err
  rw [mul_one_div,←sub_le_iff_le_add',le_div_iff₀ ok]
  change (1-∑ i ∈ G, f i-d)*ν≤_
  linarith only [a,b,e]

namespace IID
variable (a : IID (r.cell s (k+3)) μ)
include a

omit a in
theorem support_bound (d : Bool) (w : Tape (t/27)) :
    (univ.filter fun j => d=true ∧ j∈Cylinder.watch w).card ≤
    if d then Cylinder.width (t/27) else 0 := by
  cases d
  · simp
  simpa using Cylinder.count_watch w

theorem print_lower {p : ℝ} (b : Fin 27) (d : Bool) (w : Tape (t/27)) (h : 0 ≤ p)
    (e : ∀ j, (1-(r.cell s (k+3)).prob (Qualifies l))^(batch P z u l j).card ≤ p) :
    1-((t/27:ℕ)*p+((if d then Cylinder.width (t/27) else 0 : ℕ):ℝ)*(3*r.z)) ≤
      3^(t/27)*μ.prob (prints P z u l b d w) := by
  let F := slot P z u l b d w
  let A := univ.filter (fun j => d=true ∧ j∈Cylinder.watch w)
  let err (i : Fin (t/27)) := p + if i ∈ A then 3*r.z else 0
  have zo := r.outside
  have nonneg (i) : 0≤err i := by
    unfold err
    split <;> positivity
  have bound (i) : 1-3*μ.prob (F i) ≤ err i := by
    unfold F slot err A
    simp only [mem_filter,mem_univ,true_and]
    by_cases q : d=true ∧ i∈Cylinder.watch w
    · simp only [q]
      exact (a.tight_mark _ _ _).trans (add_le_add_left (e _) _)
    simp only [q,decide_false,ite_false,add_zero]
    exact (a.loose_mark _ _ _).trans (e _)
  have f := prod_loss univ (fun i => 3*μ.prob (F i)) err
    (fun i => mul_nonneg (by norm_num) (μ.prob_pos _)) nonneg bound
  let raw := fun j => batch P z u l (pin b j)
  have disjoint : (↑(univ : Finset (Fin (t/27))) : Set (Fin (t/27))).PairwiseDisjoint raw :=
    fun _ _ _ _ e => disjoint_left.mpr fun _ m n => e (pins (batch_unique m n)).2
  unfold prints
  rw [a.all (f:=raw) (E:=F) (fun _ _ => slot_depends _ _ _ _ _ _ _ _) disjoint]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at f
  have sum : (∑ i, err i) ≤ (t/27:ℕ)*p+((if d then Cylinder.width (t/27) else 0 : ℕ):ℝ)*(3*r.z) := by
    unfold err
    rw [sum_add_distrib,←sum_filter,filter_mem_eq_inter,univ_inter,
      sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_univ,Fintype.card_fin]
    have card : (A.card:ℝ)≤((if d then Cylinder.width (t/27) else 0 : ℕ):ℝ) :=
      by exact_mod_cast support_bound d w
    exact add_le_add_right (mul_le_mul_of_nonneg_right card (by positivity)) _
  linarith only [f,sum]

theorem test_row {p : ℝ} (b : Fin 27) (d : Bool) (lost : Finset (Tape (t/27))) (h : 0 ≤ p)
    (e : ∀ j, (1-(r.cell s (k+3)).prob (Qualifies l))^(batch P z u l j).card ≤ p) :
    μ.prob (fun x => ¬∃ w, w∉lost ∧ prints P z u l b d w x) ≤
      (t/27:ℕ)*p+((if d then Cylinder.width (t/27) else 0 : ℕ):ℝ)*(3*r.z)+lost.card*(1/3^(t/27)) := by
  have n : (Fintype.card (Tape (t/27)):ℝ)=3^(t/27) := by simp [Tape,Color]
  have z0 := r.outside
  have v : (fun x => ∃ w, w∉lost ∧ prints P z u l b d w x) =
      fun x => ∃ w∈univ \ lost, prints P z u l b d w x := by
    funext x
    simp [mem_sdiff]
  rw [μ.complement,v, union_exact μ _ (prints P z u l b d)
    (fun _ _ _ _ _ u v => prints.single u v)]
  exact sum_good _ _ lost (fun w => μ.prob (prints P z u l b d w)) n (by positivity)
    (by positivity) (fun w => a.print_lower b d w h e)


-- Losing a color at b can matter only if every earlier row was obstructed.
-- The event at b and the earlier obstructions use disjoint strips.
omit a in
theorem prefix_cost {ι α : Type} {ν : Lottery (ι → α)} {p₀ : Lottery α}
    (law : IID p₀ ν) (f : Fin 27 → Finset ι)
    (apart : (↑(univ : Finset (Fin 27)) : Set (Fin 27)).PairwiseDisjoint f)
    (A B : Fin 27 → (ι → α) → Prop) {y : ℝ} (pos : 0 ≤ y)
    (usesA : ∀ i, Uses (f i) (A i)) (usesB : ∀ i, Uses (f i) (B i))
    (small : ∀ i, ν.prob (A i) ≤ 1/8) (bad : ∀ i, ν.prob (B i) ≤ y) :
    ν.prob (fun x => ∃ b ∈ univ, B b x ∧ ∀ j < b, A j x) ≤ y*(8/7) := by
  let R (b : Fin 27) (x : ι → α) := B b x ∧ ∀ j < b, A j x
  have point (b : Fin 27) : ν.prob (R b) ≤ y*(1/8)^b.val := by
    let T (i : Fin 27) := if i=b then B i else A i
    have uses (i) : Uses (f i) (T i) := by
      unfold T
      split
      · exact usesB _
      exact usesA _
    have eq : R b=(fun x => ∀ i ∈ insert b (Iio b), T i x) := by
      funext x
      have hb : T b=B b := ite_eq_left rfl
      simp only [R,forall_mem_insert,mem_Iio,hb]
      apply propext
      apply and_congr_right
      intro _
      exact forall_congr' fun j => forall_congr' (fun h => by
        rw [show T j=A j by simp [T,ne_of_lt h]])
    rw [eq,law.all (f:=f) (fun i _ => uses i)
      (fun i _ j _ h => apart (mem_univ i) (mem_univ j) h),prod_insert (by simp)]
    have first : ν.prob (T b) ≤ y := by simpa [T] using bad b
    have rem := prod_upper (Iio b) (fun i => ν.prob (T i)) (c:=1/8)
      (fun _ _ => ν.prob_pos _) (fun i h => by
        rw [show T i=A i by simp [T,ne_of_lt (mem_Iio.mp h)]]
        exact small i)
    rw [Fin.card_Iio] at rem
    exact mul_le_mul first rem (prod_nonneg fun _ _ => ν.prob_pos _) pos
  refine (ν.union univ R).trans ((sum_le_sum (fun i _ => point i)).trans ?_)
  rw [←mul_sum, Fin.sum_univ_eq_sum_range (fun j => (1/8:ℝ)^j)]
  apply mul_le_mul_of_nonneg_left _ pos
  have h := geom_sum_mul_neg (1/8:ℝ) 27
  linarith only [h, pow_nonneg (by norm_num : 0 ≤ (1/8:ℝ)) 27]

theorem test_bound {p : ℝ} (cover : t=27*(t/27)) (c : Color) (h : 0 ≤ p)
    (e : ∀ j, (1-(r.cell s (k+3)).prob (Qualifies l))^(batch P z u l j).card ≤ p)
    (cheap : t*p+Cylinder.width (t/27)*(3*r.z) ≤ 1/8) :
    μ.prob (fun x => ¬struck P z u l c x) ≤ 27*(t*p) +
      ((t*p+Cylinder.width (t/27)*(3*r.z))^27 +
        (t*p+(Cylinder.loss (t/27) (opp c)).card*(1/3^(t/27)))*(8/7)) := by
  let A := fun b x => ¬safeCopy P z u l b x
  let B := fun b x => ¬liveCopy P z u l c b x
  let C := fun b x => ¬filled P z u l b x
  have p27 : (t/27:ℕ)*p≤t*p := mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show t/27≤t by omega)) h
  have hA (b) : μ.prob (A b)≤t*p+Cylinder.width (t/27)*(3*r.z) := by
    have d := a.test_row (P:=P) (z:=z) (u:=u) (l:=l) b true ∅ h e
    simp only [notMem_empty,not_false_eq_true,true_and,ite_true,card_empty,Nat.cast_zero,zero_mul,add_zero] at d
    exact d.trans (add_le_add_left p27 _)
  have hB (b) : μ.prob (B b)≤t*p+(Cylinder.loss (t/27) (opp c)).card*(1/3^(t/27)) := by
    have d := a.test_row (P:=P) (z:=z) (u:=u) (l:=l) b false (Cylinder.loss (t/27) (opp c)) h e
    simp only [Bool.false_eq_true,ite_false,Nat.cast_zero,zero_mul,add_zero] at d
    exact d.trans (add_le_add_left p27 _)
  have hC (b) : μ.prob (C b)≤t*p := by
    have d := a.test_row (P:=P) (z:=z) (u:=u) (l:=l) b false ∅ h e
    simp only [notMem_empty,not_false_eq_true,true_and,Bool.false_eq_true,ite_false,card_empty,
      Nat.cast_zero,zero_mul,add_zero] at d
    exact d.trans p27
  let early := fun x => ∃ b ∈ univ, B b x ∧ ∀ j < b, A j x
  let noneSafe := fun x => ∀ b ∈ univ, A b x
  have useA (b) : Uses (strip P z u l b) (A b) :=
    fun x y q => congrArg Not (strip_uses P z u l b x y q)
  have useB (b) : Uses (strip P z u l b) (B b) :=
    fun x y q => congrArg Not (live_uses P z u l c b x y q)
  refine (two_events μ (fun x => ∃ b∈univ, C b x) (fun x => noneSafe x ∨ early x) ?_).trans
    (add_le_add ?_ ((two_events μ noneSafe early (fun _ q => q)).trans (add_le_add ?_ ?_)))
  · intro x lose
    by_cases ok : ∀ b, filled P z u l b x
    swap
    · obtain ⟨i,f⟩ := not_forall.mp ok
      exact .inl ⟨i,mem_univ _,f⟩
    right
    let V := univ.filter (fun b => safeCopy P z u l b x)
    by_cases good : V.Nonempty
    · right
      have valid := (mem_filter.mp (min'_mem _ good)).2
      have fail : ¬∀ b ≤ V.min' good, liveCopy P z u l c b x :=
        fun q => lose ⟨cover,ok,V.min' good,valid,q⟩
      obtain ⟨b,hb⟩ := not_forall.mp fail
      obtain ⟨le,miss⟩ := not_imp.mp hb
      refine ⟨b,mem_univ _,miss,?_⟩
      intro i lo clear
      have low := min'_le V i (mem_filter.mpr ⟨mem_univ _,clear⟩)
      exact (not_lt.mpr low) (lt_of_lt_of_le lo le)
    exact .inl (fun b mb safe => good ⟨b,mem_filter.mpr ⟨mb,safe⟩⟩)
  · simpa only [card_univ,Fintype.card_fin,Nat.cast_ofNat] using
      bounded_union μ univ C (fun i _ => hC i)
  · unfold noneSafe
    rw [a.all (f:=strip P z u l) (E:=A) (fun i _ => useA i) (strip_apart _ _ _ _)]
    simpa only [card_univ,Fintype.card_fin] using
      prod_upper univ (fun i => μ.prob (A i)) (fun _ _ => μ.prob_pos _) (fun i _ => hA i)
  · exact prefix_cost a (strip P z u l) (strip_apart _ _ _ _) A B
      (add_nonneg (mul_nonneg (Nat.cast_nonneg _) h)
        (mul_nonneg (Nat.cast_nonneg _) (one_div_nonneg.mpr (by positivity))))
      useA useB (fun i => (hA i).trans cheap) hB

end IID
end
end Barrier.Sampling
