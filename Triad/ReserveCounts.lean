import Triad.ReserveWeight

-- Sum the cell counts on the reserved gaps first, keeping the exceptional event fixed.
namespace Barrier.Sampling.Reserve
noncomputable section
open Finset Nat
open scoped Classical
open Triad
variable {r : Rates} {g s v a b k h n A B : ℕ} {S : Finset (Fin g)}
  {μ : Lottery (Field g s)}

def residents (S : Finset (Fin g)) (Y : Field g s) := ∑ j∈S, (tags (Y j)).length
def outsiders (S : Finset (Fin g)) (Y : Field g s) := ∑ j∈S, others (Y j)
def valid (v : ℕ) (S : Finset (Fin g)) (Y : Field g s) := ∀ j∈S, (Y j).length < v

def aggregate (v : ℕ) (S : Finset (Fin g)) (a b : ℕ) (Y : Field g s) :=
  valid v S Y ∧ residents S Y=a ∧ outsiders S Y=b

def trail (v : ℕ) (S : Finset (Fin g)) (k a b : ℕ) (Y : Field g s) (w : Cell s) :=
  w.length < k ∧ valid v S Y ∧ (tags w).length + residents S Y=a ∧ others w + outsiders S Y=b

theorem aggregate_uses (v a b : ℕ) (S : Finset (Fin g)) :
    Uses S (aggregate (s:=s) v S a b) := by
  intro X Y e
  have x : residents S X=residents S Y := sum_congr rfl fun i h => by rw [e i h]
  have y : outsiders S X=outsiders S Y := sum_congr rfl fun i h => by rw [e i h]
  have t : valid v S X=valid v S Y := by
    unfold valid
    exact propext (forall_congr' fun i => forall_congr' fun z => by rw [e i z])
  rw [aggregate,aggregate,x,y,t]

theorem same_tail {i : Fin g} (h : i∉S) (Y : Field g s) (w : Cell s) :
    aggregate v (insert i S) a b (Function.update Y i w) = trail v S v a b Y w := by
  have e : ∀ j∈S, Function.update Y i w j=Y j :=
    fun j t => Function.update_of_ne (by rintro rfl;contradiction) _ _
  have x : residents S (Function.update Y i w)=residents S Y := sum_congr rfl fun j t => by rw [e j t]
  have y : outsiders S (Function.update Y i w)=outsiders S Y := sum_congr rfl fun j t => by rw [e j t]
  have t : valid v S (Function.update Y i w)=valid v S Y := by
    unfold valid
    exact propext (forall_congr' fun i => forall_congr' fun z => by rw [e i z])
  rw [aggregate,trail]
  unfold residents outsiders valid at *
  simp only [forall_mem_insert,Function.update_self,sum_insert h,x,y,t,and_assoc]


def tailProb (r : Rates) (μ : Lottery (Field g s)) (v : ℕ) (S : Finset (Fin g)) (k a b : ℕ) :=
  μ.avg fun Y => (r.cell s k).prob (trail v S k a b Y)

theorem tail_step (r : Rates) (μ : Lottery (Field g s)) (v : ℕ) (S : Finset (Fin g)) (k a b : ℕ) :
    tailProb r μ v S (k+1) a b = r.x * μ.prob (aggregate v S a b) +
      r.y * (if 0<a then tailProb r μ v S k (a-1) b else 0) +
      r.z * (if 0<b then tailProb r μ v S k a (b-1) else 0) := by
  have point (Y : Field g s) :
      (r.cell s (k+1)).prob (trail v S (k+1) a b Y) =
        r.x * flag (aggregate v S a b Y) +
        r.y * (if 0<a then (r.cell s k).prob (trail v S k (a-1) b Y) else 0) +
        r.z * (if 0<b then (r.cell s k).prob (trail v S k a (b-1) Y) else 0) := by
    rw [r.step]
    have stop : trail v S (k+1) a b Y [] = aggregate v S a b Y := by simp [trail,aggregate]
    have res (u : Tag s) : (r.cell s k).prob (fun w => trail v S (k+1) a b Y (some u :: w)) =
        if 0<a then (r.cell s k).prob (trail v S k (a-1) b Y) else 0 := by
      by_cases e : 0<a
      · rw [ite_eq_left e]
        apply congrArg (r.cell s k).prob
        funext w
        simp only [trail,List.length_cons,tags_some,others_some,Nat.add_lt_add_iff_right]
        rw [show (tags w).length+1+residents S Y=a ↔ (tags w).length+residents S Y=a-1 by omega]
      rw [ite_eq_right e]
      simp [trail,show a=0 by omega,Lottery.prob,flag,Lottery.const]
    have out : (r.cell s k).prob (fun w => trail v S (k+1) a b Y (none :: w)) =
        if 0<b then (r.cell s k).prob (trail v S k a (b-1) Y) else 0 := by
      by_cases e : 0<b
      · rw [ite_eq_left e]
        apply congrArg (r.cell s k).prob
        funext w
        simp only [trail,List.length_cons,tags_none,others_none,Nat.add_lt_add_iff_right]
        rw [show others w+1+outsiders S Y=b ↔ others w+outsiders S Y=b-1 by omega]
      rw [ite_eq_right e]
      simp [trail,show b=0 by omega,Lottery.prob,flag,Lottery.const]
    simp only [stop,res,Lottery.const,out]
  unfold tailProb
  simp only [point,μ.add,μ.mul]
  by_cases a0 : 0<a <;> by_cases b0 : 0<b <;> simp only [a0,b0,ite_true,ite_false,μ.const,Lottery.prob]

theorem aggregate_le (u : IID (r.cell s v) μ) (S : Finset (Fin g)) (a b : ℕ) :
    μ.prob (aggregate v S a b) ≤ weight r S.card a b := by
  induction S using Finset.induction_on generalizing a b
  · by_cases e : 0=a ∧ 0=b
    · obtain ⟨rfl,rfl⟩ := e
      exact (μ.prob_le _).trans (by simp [weight])
    have z : aggregate v (∅ : Finset (Fin g)) a b = (fun _ : Field g s => False) := by
      funext Y
      simp [aggregate,valid,residents,outsiders,e]
    rw [z]
    simp only [Lottery.prob,flag,ite_false,μ.const]
    exact weight_pos _ _ _ _
  rename_i i S w ih
  have t (k a b : ℕ) : tailProb r μ v S k a b ≤ weight r (S.card+1) a b := by
    induction k generalizing a b
    · have e (Y : Field g s) (w : Cell s) : ¬trail v S 0 a b Y w := by simp [trail]
      simp only [tailProb,Lottery.prob,flag,e,ite_false,Lottery.const]
      exact weight_pos _ _ _ _
    rename_i k prev
    rw [tail_step,←pascal]
    have l : (if 0<a then tailProb r μ v S k (a-1) b else 0) ≤
        (if 0<a then weight r (S.card+1) (a-1) b else 0) := by
      split
      · exact prev _ _
      exact le_rfl
    have d : (if 0<b then tailProb r μ v S k a (b-1) else 0) ≤
        (if 0<b then weight r (S.card+1) a (b-1) else 0) := by
      split
      · exact prev _ _
      exact le_rfl
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (ih a b) r.stop.le)
      (mul_le_mul_of_nonneg_left l r.inside)) (mul_le_mul_of_nonneg_left d r.outside)
  rw [card_insert_of_notMem w,Lottery.prob,←u.resample i]
  refine le_trans (le_of_eq ?_) (t v a b)
  refine μ.congr fun Y => (r.cell s v).congr fun z => ?_
  exact (congrArg (fun d => flag (aggregate v (insert i S) a b
    (@Function.update (Fin g) (fun _ => Cell s) d Y i z))) (Subsingleton.elim _ _)).trans
    (congrArg flag (same_tail w Y z))

variable {E : Field g s → Prop}

theorem withheld (u : IID (r.cell s v) μ) (H : Uses S E)
    {C : ℝ} (p : 0≤C)
    (pay : ∀ a≤A, ∀ b≤B, C * weight r ((Sᶜ).card) a b ≤ 1200) :
    C * μ.prob (fun Y => E Y ∧ aggregate v univ A B Y) ≤ 1200*μ.prob E := by
  let V := range (A+1) ×ˢ range (B+1)
  let prior (d : ℕ×ℕ) (Y : Field g s) :=
    E Y ∧ residents S Y+d.1=A ∧ outsiders S Y+d.2=B
  let both (d : ℕ×ℕ) (Y : Field g s) :=
    prior d Y ∧ aggregate v Sᶜ d.1 d.2 Y
  have split : μ.prob (fun Y => E Y ∧ aggregate v univ A B Y) ≤ ∑ d∈V, μ.prob (both d) := by
    refine le_trans (μ.prob_mono ?_) (μ.union V both)
    rintro Y ⟨e,j,k,l⟩
    have m : residents S Y + residents Sᶜ Y = A := (sum_add_sum_compl _ _).trans k
    have n : outsiders S Y + outsiders Sᶜ Y = B := (sum_add_sum_compl _ _).trans l
    refine ⟨(residents Sᶜ Y,outsiders Sᶜ Y),mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩,
      ⟨e,m,n⟩,fun i _ => j i (mem_univ i),rfl,rfl⟩
    · exact Nat.lt_succ_of_le ((Nat.le_add_left _ _).trans m.le)
    exact Nat.lt_succ_of_le ((Nat.le_add_left _ _).trans n.le)
  have joined (d : ℕ×ℕ) (m : d∈V) : C * μ.prob (both d) ≤ 1200 * μ.prob (prior d) := by
    have localUse : Uses S (prior d) := by
      intro X Y e
      have x : residents S X=residents S Y := sum_congr rfl fun i h => by rw [e i h]
      have y : outsiders S X=outsiders S Y := sum_congr rfl fun i h => by rw [e i h]
      unfold prior
      rw [H _ _ e,x,y]
    have w := u.events localUse (aggregate_uses v d.1 d.2 Sᶜ) disjoint_compl_right
    have a := (mem_product.mp m).1
    have b := (mem_product.mp m).2
    have t := pay d.1 (Nat.lt_succ_iff.mp (mem_range.mp a)) d.2 (Nat.lt_succ_iff.mp (mem_range.mp b))
    unfold both
    rw [w,mul_comm (μ.prob (prior d)),←mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (aggregate_le u _ _ _) p).trans t)
      (μ.prob_pos _)
  have bound : ∑ d∈V, μ.prob (prior d) ≤ μ.prob E := by
    rw [←μ.count V prior]
    refine μ.mono fun Y => ?_
    by_cases q : E Y
    · rw [flag,ite_eq_left q]
      norm_cast
      apply card_le_one.mpr
      intro a qa b qb
      simp only [mem_filter] at qa qb
      obtain ⟨_,u,w⟩ := qa.2
      obtain ⟨_,x,y⟩ := qb.2
      exact Prod.ext (Nat.add_left_cancel (u.trans x.symm)) (Nat.add_left_cancel (w.trans y.symm))
    simp [flag,prior,q]
  refine (mul_le_mul_of_nonneg_left split p).trans ?_
  rw [mul_sum]
  refine (sum_le_sum joined).trans ?_
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left bound (by norm_num)

end
end Barrier.Sampling.Reserve
