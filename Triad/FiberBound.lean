-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.RecoverTags
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Transfer any failure test on the array of gaps, weighted by
all rooted orders and all labelings of the track. -/
namespace Barrier.Sampling
noncomputable section
open Finset
open scoped Classical
open Triad Lift Assemble
variable {α : Type} {B : ℕ → Type} {g A b s i : ℕ} {a D E : List α} {o : α}
    {F : Fleet α B} [Fintype (B i)] {τ σ : B i → Tag s} {X : Field g s}

def casesOf (F : Fleet α B) (a : List α) (o : α) (i : ℕ) [Fintype (B i)]
    (Q : (B i → Tag s) → Gaps (B i) g → Lift.Mask g → Prop) :=
  ((orders a o) ×ˢ univ).filter
    (fun w : Pairing α (B i) s => offTrack F i (Q w.2) w.1)

-- Fix the first anchor before counting the orderings in each category.
def rootBins (G I : α → Bool) (a : List α) (o : α) :=
  orders (a.filter G) o ×ˢ
  (a.filter I).permutations.toFinset ×ˢ
  (a.filter (other G I)).permutations.toFinset

theorem rooted_bin {G I : α → Bool} (v : o∈a) (l : G o=true)
    (q : D∈orders a o) : records G I D ∈ rootBins G I a o := by
  obtain ⟨⟨t,rfl⟩,p⟩ := (mem_orders v).mp q
  simp only [rootBins,records,mem_product,List.mem_toFinset,List.mem_permutations,
    mem_orders (List.mem_filter.mpr ⟨v,l⟩)]
  refine ⟨⟨?_,p.filter _⟩,p.filter _,p.filter _⟩
  rw [List.filter_cons_of_pos l]
  exact rooted.cons _ _

theorem root_count {G I : α → Bool} (d : a.Nodup) (v : o∈a) (l : G o=true)
    (u : (a.filter G).length=g) (p : (a.filter I).length=A)
    (q : (a.filter (other G I)).length=b) :
    g*(rootBins G I a o).card=orderings g A b := by
  have z (Q : α → Bool) : (a.filter Q).permutations.toFinset.card=(a.filter Q).length.factorial :=
    (List.toFinset_card_of_nodup (List.nodup_permutations _ (d.filter Q))).trans
      (List.length_permutations _)
  have f : o ∈ a.filter G := List.mem_filter.mpr ⟨v,l⟩
  have h : 0<g := by rw [←u];exact List.length_pos_of_mem f
  have t : g*volume g=g.factorial := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    rw [Nat.factorial_succ]
    rfl
  rw [rootBins,card_product,card_product,orders_card (d.filter G) f,z,z,u,p,q,orderings]
  rw [←mul_assoc,t,mul_assoc]

open Real Nat
variable {m n g A b : ℕ}

theorem upper_stirling (p : 0<n) (h : m≤n) :
    (m.factorial:ℝ) ≤ 3 * √n * ((m:ℝ) / exp 1)^m := by
  by_cases z : m=0
  · have l : (1:ℝ)≤n := by exact_mod_cast p
    have d := Real.sqrt_le_sqrt l
    rw [Real.sqrt_one] at d
    rw [z, Nat.factorial_zero,Nat.cast_one,pow_zero]
    linarith
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero z
  have t := Stirling.stirlingSeq'_antitone (Nat.zero_le k)
  change Stirling.stirlingSeq (k+1)≤Stirling.stirlingSeq 1 at t
  rw [Stirling.stirlingSeq_one,Stirling.stirlingSeq] at t
  refine ((div_le_iff₀ (by positivity)).mp t).trans ?_
  rw [←mul_assoc,Real.sqrt_mul (by norm_num : (0:ℝ)≤2),←mul_assoc,
    div_mul_cancel₀ _ (by positivity)]
  have l := Real.sqrt_le_sqrt (show (((k+1:ℕ):ℝ)) ≤ n by exact_mod_cast h)
  exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith only [Real.exp_one_lt_d9]) l
    (by positivity) (by norm_num)) (by positivity)

theorem lower_stirling (n : ℕ) :
    √n * ((n:ℝ) / exp 1)^n ≤ (n.factorial:ℝ) := by
  refine le_trans ?_ (Stirling.le_factorial_stirling n)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.sqrt_le_sqrt
  exact le_mul_of_one_le_left (by positivity) (by linarith only [Real.pi_gt_three])

theorem cut_penalty (p : 0<n) (t : g+A+b=n) :
    (g.factorial:ℝ) * A.factorial * b.factorial * (n:ℝ)^n ≤
      27 * n * (n.factorial:ℝ) * g^g * A^A * b^b := by
  let e := exp 1
  let u := √n
  have x : (g.factorial:ℝ)*A.factorial*b.factorial ≤
      (3*u*(g/e)^g)*(3*u*(A/e)^A)*(3*u*(b/e)^b) :=
    mul_le_mul (mul_le_mul (upper_stirling p (by omega)) (upper_stirling p (by omega)) (by positivity)
      (by positivity)) (upper_stirling p (by omega)) (by positivity) (by positivity)
  have f : u*u=(n:ℝ) := Real.mul_self_sqrt (by positivity)
  apply le_of_mul_le_mul_right _ (by positivity : 0<e^n)
  have r : u*((n:ℝ)^n) ≤ (n.factorial:ℝ)*e^n := by
    have d := lower_stirling n
    rw [div_pow,←mul_div_assoc] at d
    exact (div_le_iff₀ (by positivity)).mp d
  calc
    _ ≤ (3*u*(g/e)^g)*(3*u*(A/e)^A)*(3*u*(b/e)^b)*(n:ℝ)^n*e^n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right x (by positivity)) (by positivity)
    _ = 27*(u*u)*(u*(n:ℝ)^n)*g^g*A^A*b^b := by
      have z : e^n=e^g*e^A*e^b := by rw [←pow_add,←pow_add,t]
      have eq (k : ℕ) : ((k:ℝ)/e)^k*e^k = (k:ℝ)^k := by
        rw [←mul_pow,div_mul_cancel₀ _ (by positivity)]
      rw [z]
      calc
        _ = 27*(u*u)*(u*(n:ℝ)^n)*((g/e)^g*e^g)*((A/e)^A*e^A)*((b/e)^b*e^b) := by ring
        _ = _ := by rw [eq,eq,eq]
    _ ≤ 27*n*((n.factorial:ℝ)*e^n)*g^g*A^A*b^b := by
      rw [f]
      gcongr
    _ = _ := by ring

variable {r : Rates} {v p : ℝ} {T : ℕ}
theorem Composition.tight (h : Composition r g A b n) (s : ℕ) :
    (orderings g A b:ℝ)≤27*n*n.factorial*mass r g A b s*(3^s)^A := by
  have p := h.alphabet
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<(n:ℝ)^n)
  rw [mul_assoc _ (((3:ℝ)^s)^A),mul_assoc _ (mass r g A b s),←mul_assoc (mass _ _ _ _ _),
    h.reweight]
  unfold orderings
  push_cast
  exact (cut_penalty p h.size).trans_eq (by ring)

theorem Composition.restricted (h : Composition r g A b n) (e : 2≤n) (f : n≤2*g)
    (q : 0≤p) (u : 128*(n:ℝ)^5*T*p≤2)
    (m : (g:ℝ)*v*mass r g A b s≤orderings g A b*p) :
    ((T:ℝ)*n^4)*(v/(3^s)^A)≤(volume n:ℝ) := by
  have t := m.trans (mul_le_mul_of_nonneg_right (h.tight s) q)
  have y : (g:ℝ)*v≤27*n*n.factorial*(3^s)^A*p := by
    apply le_of_mul_le_mul_right _ (h.positive s)
    exact t.trans_eq (by ac_rfl)
  have k : n.factorial=n*volume n := by
    unfold volume
    cases n
    · omega
    exact Nat.factorial_succ _
  rw [k,Nat.cast_mul] at y
  have a : (n:ℝ)≤2*g := by exact_mod_cast f
  have b : v≤54*n*volume n*(3^s)^A*p := by
    have d := y.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right a (Nat.cast_nonneg _)) (by positivity))
        (by positivity)) q)
    apply le_of_mul_le_mul_left _ (by exact_mod_cast h.pos : 0<(g:ℝ))
    exact d.trans_eq (by ring)
  have b2 : ((T:ℝ)*n^4)*(54*n*p)≤1 := by
    have w : 0≤(n:ℝ)^5*T*p := by positivity
    linarith only [u,w]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<(3^s)^A)
  rw [mul_assoc ((T:ℝ)*n^4),div_mul_cancel₀ _ (by positivity)]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ)≤(T:ℝ)*n^4)
    _ = (((T:ℝ)*n^4)*(54*n*p))*((volume n:ℝ)*(3^s)^A) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) b2

variable {Q : (B i → Tag s) → Gaps (B i) g → Lift.Mask g → Prop}
  {r : Rates} {μ : Lottery (Field g s)}

theorem case_info {w : Pairing α (B i) s} (v : o∈a) (y : w∈casesOf F a o i Q) :
    w.1.Perm a ∧ offTrack F i (Q w.2) w.1 :=
  by
    obtain ⟨t,l⟩ := mem_filter.mp y
    exact ⟨((mem_orders v).mp (mem_product.mp t).1).2,l⟩

theorem Census.fibers (m : Census F a i g A b) (v : o∈a) (l : F.anchor o=true)
    (u : IID (r.cell s (a.length+3)) μ) (E : Field g s → Prop)
    (h : ∀ X τ W M, Models X τ W M → ¬E X → Q τ W M) :
    (g:ℝ)*(casesOf F a o i Q).card*mass r g A b s≤orderings g A b*μ.prob E := by
  rw [←root_count m.plain v l m.anchors m.letters m.outside,Nat.cast_mul,mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine by_labels μ _ _ (relation F i) _ (fun w => records F.anchor (F.belongs i) w.1)
    ?_ (fun _ t => rooted_bin v l (mem_product.mp (mem_filter.mp t).1).1)
    (fun _ t _ _ d _ => m.recover_pair (case_info v t).1 d)
  rintro ⟨D,τ⟩ y
  obtain ⟨p,w⟩ := case_info v y
  change D.Perm a at p
  change offTrack F i (Q τ) D at w
  obtain ⟨M,W,rfl,c,k⟩ := w
  refine ⟨observed (F.belongs i) (τ ∘ F.name i) W,flat c _ _,?_,
    u.observed_mass c (F.away i) p _ m.letters m.outside⟩
  exact by_contra fun l => k (h _ _ _ _ (observe_fleet F i W τ) l)

theorem Census.transferred (m : Census F a i g A b) (v : o∈a) (l : F.anchor o=true) (n : 2≤a.length) (f : a.length≤2*g)
    (c : Composition r g A b a.length) (u : IID (r.cell s (a.length+3)) μ)
    (E : Field g s → Prop) (w : 128*(a.length:ℝ)^5*F.count*μ.prob E≤2)
    (h : ∀ X τ W M, Models X τ W M → ¬E X → Q τ W M) :
    (F.count:ℝ)*(a.length:ℝ)^4*(∑ D∈orders a o, (Lottery.all (B i → Tag s)).prob
      (fun τ => offTrack F i (Q τ) D))≤(volume a.length:ℝ) := by
  rw [uniform_sum (orders a o) (fun D τ => offTrack F i (Q τ) D),
    m.wide,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  exact c.restricted n f (μ.prob_pos _) w (m.fibers v l u E h)

end
end Barrier.Sampling
