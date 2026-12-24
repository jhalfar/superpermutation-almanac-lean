-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.SparseTail

/-! Below the top level, there are many more independent
edges than needed for concentration. -/
namespace Barrier.Lift.Growth
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring _root_.Barrier.Lift.Layout
open scoped Classical
set_option synthInstance.maxSize 4096
variable {S H n j i k l h g t B : ℕ} {b d m : Width} {K : Arity} {c : Config}

def rate (S h : ℕ) := 3^(upper S h+h+2)

theorem rate_pos (S h : ℕ) : 0<rate S h := Nat.pow_pos (by decide)

theorem rate_large (l : h≠H) : 4*rate S h≤3^(edgePrice S B H h) := by
  rw [edgePrice,ite_eq_right l,rate]
  apply le_trans (Nat.mul_le_mul_right _ (by decide : 4≤3^2))
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem exponent_slack (B : ℕ) : 800*B≤3^(12+B/600) := by
  have e : B/600<3^(B/600) := Nat.lt_pow_self (by decide)
  rw [pow_add]
  omega

theorem after_room (v : Reach S B H) (p : 1 ≤ h) (r : h < H) :
    total (digits S B H) (h-1)+2*depths S h ≤ B := by
  have y := total_mono (digits S B H) r
  have a := (digits_size S B H h p).1
  have b := (digits_size S B H (h+1) (by omega)).1
  have e := depths_mono S (show h≤h+1 by omega)
  have f := total_succ (digits S B H) (h-1)
  rw [Nat.sub_add_cancel p] at f
  rw [digits_total v,total_succ] at y
  omega

theorem top_card (v : Reach S B H) :
    (edges (arity (digits S B H)) H H).card≤3^upper S H := by
  rw [edge_card,Icc_self,prod_singleton]
  have u := arity_eq (digits S B H) v.pos
  have y := (digits_size S B H H v.pos).2
  have k := y.trans (cap_upper S H)
  exact le_trans (by omega : arity (digits S B H) H≤3^digits S B H H) (Nat.pow_le_pow_right (by decide) k)

theorem plentiful (v : Reach S B H) (p : 1≤h) (q : h≤H) (r : h≠H) :
    2*rate S h*(200*B)≤(edges (arity (digits S B H)) H h).card := by
  let l := total (digits S B H) (h-1)
  have t := upper_sum v p
  have e := lower_short v.base p
  have f := v.base
  have y : 12+B/600+(upper S h+h+2+l)≤B := by
    have large := v.large
    have a := after_room v p (lt_of_le_of_ne q r)
    have z := (geom S (h-1)).2
    rw [Nat.sub_add_cancel p,total_paid] at z
    have y := slack_upper S (h-1)
    have u : 10*l+286*S ≤ 286*depths S h+285 := by
      unfold l
      rw [digits,fill_eq,total_paid]
      omega
    rw [upper_at _ p,paddedWidth,cap]
    unfold l at *
    split <;> omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2*3^l)
  refine le_trans ?_ (show 3^B≤2*3^l*(edges (arity (digits S B H)) H h).card by
    rw [mul_assoc,Nat.mul_comm (3^l)];exact edge_lower v p q)
  calc
    _ = (800*B)*(3^(upper S h+h+2)*3^l) := by unfold rate;ring
    _ ≤ _ := Nat.mul_le_mul_right _ (exponent_slack B)
    _ ≤ _ := by rw [←pow_add,←pow_add];exact Nat.pow_le_pow_right (by decide) y

end
end Barrier.Lift.Growth
