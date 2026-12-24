-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.LeafPrice

/-! Apart from the volume of the index fields, the ratio of the
two counts is bounded above and below by fixed constants. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096
open Finset
variable {K : Arity} {c : Config} {d b : Width} {X Y : Badge}
  {i j k h r n m : ℕ} {p q : Job} {w v : Demand} {z : Box}

def rent (extra : ℕ) := heads.card*3*3^extra
def base (K : Arity) (c : Config) := c.A^c.k*((lights K c.H).card*(files c.H).card)

theorem deck_card (a : Sized K c d b) :
    (deck K c d).card=rent (d 0)*volume d c.H*((phaseDeck c.H).card*base K c) := by
  simp only [deck,card_product,card_univ,clocks_card a,lines_card,rent,base,ZMod.card]
  ac_rfl

theorem free_card (K : Arity) (c : Config) :
    (stock K c).free.card=64*((options c.H).card*base K c) := (stock K c).card

theorem rent_pos (n : ℕ) : 0<rent n := by
  have a : Flat heads := Flat.padSet
  exact Nat.mul_pos (Nat.mul_pos (card_pos.mpr a.room) (by decide)) (Nat.pow_pos (by decide))

theorem volume_cost (a : Sized K c d b) :
    volume d c.H*(stock K c).free.card≤64*(deck K c d).card := by
  rw [deck_card a,free_card,Nat.mul_left_comm (volume _ _)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (rent_pos _))
     (Nat.mul_le_mul_right _ (phase_card _).1))

theorem leaf_cost (a : Sized K c d b) (h : ∀ j, 1≤j → j≤c.H → j+2≤d j) :
    16*(deck K c d).card ≤ rent (d 0)*((branches K c.H).card*(stock K c).free.card) := by
  rw [deck_card a,free_card,mul_assoc (rent (d 0)),Nat.mul_left_comm 16]
  refine Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left 16 (Nat.mul_le_mul (leaf_bounds a h).2
    (Nat.mul_le_mul_right (base K c) (phase_card c.H).2))) ?_)
  exact le_of_eq (by ring)

end
end Barrier.Lift.Wiring



-- A quadratic minorant retains the gain from small, independent losses.
namespace Barrier.Lift.Wiring
noncomputable section
open Finset
open scoped Classical
variable {ι : Type*} {S : Finset ι} {v : ι → ℝ}

def lossFloor (x : ℝ) : ℝ := 1-1001/1000*x+2/5*x^2

theorem floor_step {x y : ℝ} (p : 0 ≤ x) (q : 0 ≤ y)
    (a : x ≤ 1/1000) (b : y ≤ 1/2) :
    lossFloor (x+y) ≤ (1-x)*lossFloor y := by
  have d : 0 ≤ 1/1000 + 201/1000*y-2/5*y^2-2/5*x := by
    nlinarith only [a,q,mul_le_mul_of_nonneg_left b q]
  unfold lossFloor
  linarith only [mul_nonneg p d]

theorem floor_product (p : ∀ i∈S, 0 ≤ v i)
    (a : ∀ i∈S, v i ≤ 1/1000) (b : ∑ i∈S, v i ≤ 1/2) :
    lossFloor (∑ i∈S, v i) ≤ ∏ i∈S, (1-v i) := by
  induction S using Finset.induction_on
  · simp [lossFloor]
  rename_i j s z ih
  rw [sum_insert z,prod_insert z]
  rw [sum_insert z] at b
  have u := p j (mem_insert_self _ _)
  have w := a j (mem_insert_self _ _)
  have ps : ∀ i∈s, 0 ≤ v i := fun i h => p i (mem_insert_of_mem h)
  have r : ∑ i∈s, v i ≤ 1/2 := by linarith
  have t := ih ps (fun i h => a i (mem_insert_of_mem h)) r
  exact (floor_step u (sum_nonneg ps) w r).trans (mul_le_mul_of_nonneg_left t (by linarith))

theorem floor_near {x : ℝ} (t : x ≤ 1/2) :
    299/500 ≤ lossFloor x := by
  unfold lossFloor
  nlinarith [sq_nonneg (x-1/2)]

theorem lower_density (f : ι → ℕ) {a b : ℕ} (u : 0 < b)
    (p : (a:ℝ)/b ≤ ∏ i∈S, (1-1/(3:ℝ)^f i)) :
    a*(∏ i∈S, 3^(f i)) ≤ b*∏ i∈S, (3^(f i)-1 : ℕ) := by
  have one (i : ι) : 1≤(3:ℝ)^f i := one_le_pow₀ (by norm_num)
  have pos (i : ι) : 0<(3:ℝ)^f i := lt_of_lt_of_le zero_lt_one (one i)
  have ub : (0:ℝ)<b := by exact_mod_cast u
  have z (i : ι) : 1-1/(3:ℝ)^f i = (((3^f i-1:ℕ):ℝ))/(3:ℝ)^f i := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide : (0:ℕ)<3)),Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,
      sub_div,div_self (pos _).ne']
  simp only [z,prod_div_distrib] at p
  have q := (div_le_div_iff₀ ub (prod_pos fun i (_ : i∈S) => pos i)).mp p
  rw [mul_comm _ (b:ℝ)] at q
  exact_mod_cast q

theorem phase_density (H : ℕ) :
    299*(phaseDeck H).card ≤ 500*(options H).card := by
  simp only [phaseDeck,options,range_card,card_erase_of_mem (strings_zero _),strings_card]
  apply lower_density _ (by decide)
  have t := sparse_loss H
  refine le_trans ?_ (survival (S:=stages H) (v:=fun i => 1/(3:ℝ)^phaseWidth i.2)
    (fun _ _ => by positivity) (fun _ _ => ?_))
  · push_cast
    linarith
  exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))

theorem shrinkage (n : ℕ) :
    (∑ i∈range n, 1/(3:ℝ)^(i+2))+1/(2*3^(n+1)) ≤ 1/6 := by
  induction n
  · norm_num
  rename_i n ih
  rw [sum_range_succ,show n+2=n+1+1 by omega,pow_succ _ (n+1)]
  refine le_trans (le_of_eq ?_) ih
  ring

open Timeline Timeline.Job Marker Ledger Tail
variable {K : Arity} {c : Config} {d b : Width}

theorem branch_density (a : Sized K c d b) (h : ∀ j, 1≤j → j≤c.H → j+2≤d j) :
    17*volume d c.H ≤ 18*(branches K c.H).card := by
  rw [branch_card]
  have e : ∏ i∈Icc 1 c.H, K i=∏ i∈Icc 1 c.H, (3^d i-1:ℕ) := by
    refine prod_congr rfl fun i t => ?_
    rw [←a.children i (mem_Icc.mp t).1 (mem_Icc.mp t).2,Nat.add_sub_cancel]
  rw [e]
  refine lower_density _ (by decide)
    (le_trans ?_ (survival (fun i _ => by positivity) (fun i _ => ?_)))
  · have g := shrinkage (c.H+1)
    have t : range (c.H+1) = insert 0 (Icc 1 c.H) := by ext i;simp;omega
    rw [t,sum_insert (by simp : 0 ∉ Icc (1:ℕ) c.H)] at g
    have u : ∑ i∈Icc 1 c.H, 1/(3:ℝ)^d i ≤ ∑ i∈Icc 1 c.H, 1/(3:ℝ)^(i+2) := by
      refine sum_le_sum fun i e => ?_
      obtain ⟨l,w⟩ := mem_Icc.mp e
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (h _ l w))
    rw [Nat.zero_add] at g
    push_cast
    linarith only [u,g,show (0:ℝ) ≤ 1/(2*3^(c.H+1+1)) by positivity]
  exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))

theorem abundant_leaves (a : Sized K c d b)
    (h : ∀ j, 1≤j → j≤c.H → j+2≤d j) :
    36*(deck K c d).card ≤ rent (d 0)*((branches K c.H).card*(stock K c).free.card) := by
  rw [deck_card a,free_card,mul_assoc (rent (d 0)),Nat.mul_left_comm 36]
  apply Nat.mul_le_mul_left
  have paired := Nat.mul_le_mul (branch_density a h) (phase_density c.H)
  have joined := Nat.mul_le_mul_right (base K c) paired
  linarith only [joined, Nat.zero_le (volume d c.H*(phaseDeck c.H).card*base K c)]

end
end Barrier.Lift.Wiring

#print axioms Barrier.Lift.Wiring.abundant_leaves
