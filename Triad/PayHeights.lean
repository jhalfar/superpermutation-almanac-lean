-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.EdgeVolume

/-! Sum the geometric savings over heights using integer arithmetic. -/
namespace Barrier.Lift.Growth
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring _root_.Barrier.Lift.Layout
open scoped Classical
set_option synthInstance.maxSize 4096
variable {S H n j i k l h g t B : ℕ} {b d m : Width} {K : Arity} {c : Config}

theorem half_geometric (f : ℕ → ℕ) (A : ℕ) (e : ∀ i, 1≤ i → i≤H → 3^i*f i≤A) :
    2*(∑ i∈Icc 1 H, f i)≤A := by
  have h (n : ℕ) (u : n≤H) : 3^n*(2*(∑ i∈Icc 1 n, f i))+A≤3^n*A := by
    induction n with
    | zero => simp
    | succ n ih =>
      have p := ih (by omega)
      have t := e (n+1) (by omega) u
      rw [sum_Icc_succ_top (by omega),Nat.mul_add,Nat.mul_add]
      simp only [pow_succ',Nat.mul_assoc,Nat.mul_left_comm (3^n) 2] at p t ⊢
      omega
  exact Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans (h H le_rfl)) (Nat.pow_pos (by decide))

theorem geometric_budget (f : ℕ → ℕ) (A : ℕ) (e : ∀ i, 1≤ i → i≤H → 3^i*f i≤A) :
    ∑ i∈Icc 1 H, f i≤A := by
  have := half_geometric f A e
  omega

theorem slice_budget (f : ℕ → ℕ) (H : ℕ) :
    ∑ i∈Icc 1 H, f i = (∑ i∈Icc 1 (min H 12), f i) + ∑ i∈Icc 1 (H-12), f (i+12) := by
  induction H with
  | zero => simp
  | succ H ih =>
    by_cases h : H+1≤12
    · rw [min_eq_left h,Nat.sub_eq_zero_of_le h]
      simp
    rw [min_eq_right (by omega : 12≤H)] at ih
    rw [sum_Icc_succ_top (by omega),ih,min_eq_right (by omega : 12≤H+1),
        show H+1-12=(H-12)+1 by omega,sum_Icc_succ_top (by omega : 1≤H-12+1),
        show H-12+1+12=H+1 by omega,add_assoc]

theorem paired_budget (f : ℕ → ℕ) (A : ℕ)
    (e : ∀ i, 1≤ i → i≤H → 3^(i-refund i)*f i≤A) :
    ∑ i∈Icc 1 H, f i ≤ A := by
  have u := half_geometric (H:=min H 12) f A (by
    intro i p q
    simpa only [refund,ite_eq_right (by omega : ¬13≤ i),Nat.sub_zero] using e i p (by omega))
  have v := half_geometric (H:=H-12) (fun i => f (i+12)) A (by
    intro i p q
    simpa only [refund,ite_eq_left (by omega : 13≤ i+12),Nat.add_sub_cancel] using e (i+12) (by omega) (by omega))
  rw [slice_budget]
  omega

def capital (S : ℕ) := 3^extra S

theorem allowance_eq (a : 24≤S) :
    allowance (digits S B H 0) = extra S := by
  change allowance (register S) = _
  unfold allowance register extra
  by_cases z : S=24 <;> omega

theorem paid_height (a : 24≤S) (p : 1≤h) :
    h-refund h+budgetAt (digits S B H) (upper S) h ≤ extra S+total (digits S B H) (h-1) := by
  rw [budgetAt,allowance_eq a]
  have m := total_lower S B H (h-1)
  have z : depths S h = S+accumulated S (h-1)/26 := by
    conv => lhs;rw [←Nat.sub_add_cancel p,depths]
  rw [total_paid] at m
  have t := depth_linear a p
  unfold total at m
  unfold extra total refund
  split <;> omega

theorem pay_height (a : Reach S B H) (p : 1≤h) (q : h≤H) :
    3^(h-refund h)*((edges (arity (digits S B H)) H h).card*3^(budgetAt (digits S B H) (upper S) h))≤capital S*3^B := by
  have base := a.base
  have t := depth_linear base p
  let d := digits S B H
  have i := edge_upper (d:=d) p q
  rw [digits_total a] at i
  have u : h-refund h+budgetAt (digits S B H) (upper S) h≤extra S+total d (h-1) := paid_height base p
  rw [Nat.mul_left_comm,←pow_add]
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<3) u)).trans ?_
  rw [pow_add,Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ i

theorem pay_all (a : Reach S B H) :
    ∑ h∈Icc 1 H, (edges (arity (digits S B H)) H h).card*3^(budgetAt (digits S B H) (upper S) h)≤capital S*3^B :=
  paired_budget _ _ (fun _ p q => pay_height a p q)

theorem reserve (a : Reach S B H) (e : t≤3^S) : depths S H*t≤3^B := by
  have p : depths S H≤3^depths S H :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) _)
  have v := a.floor
  apply le_trans (Nat.mul_le_mul p e)
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end
end Barrier.Lift.Growth
