-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.Quota
import Triad.CountSingles

/-! A uniform exceptional-probability bound before conditioning. -/
namespace Barrier.Lift.Growth
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring _root_.Barrier.Lift.Layout
open scoped Classical
set_option synthInstance.maxSize 4096
open Sampling
variable {S H n j i k l h g t B D L : ℕ} {b d m : Width} {K : Arity} {c : Config}
  {a : Branch} {z : Box} {u : Display} {r : Rates}
namespace Ticketed
variable {F : Ticketed S g n i t} {μ : Lottery (Sampling.Field g F.s)}
variable {α : Type} {X : Sampling.Field g F.s} {x : Branch} {p : Job}
  {tag : α → Tag F.s} {W : Gaps α g} {M : Lift.Mask g}

variable {A T : ℕ}
def exception (F : Ticketed S g n i t) (A : ℕ) (X : Sampling.Field g F.s) :=
  F.excess X ∨ shortfall A X

theorem typical (m : Models X tag W M) (w : ¬F.exception A X) (lab : Gap.Labels α)
    (u : lab.size=(A:ℤ)) (p : 1≤lab.size) :
    (F.press tag lab p).typical W M := by
  refine ⟨health (fun a => w (Or.inl a)) m _ _,?_⟩
  change lab.size≤2*((Gap.isolated W).card:ℤ)
  rw [u]
  have a : A≤2*(univ.filter (fun j => Alone (X j))).card :=
    le_of_not_gt fun h => w (Or.inr h)
  exact_mod_cast a.trans (Nat.mul_le_mul_left 2 m.enough)

theorem short_scale (p : 2 ≤ n) : 128*(n:ℝ)^6≤(n:ℝ)^20 := by
  have b : 2≤(n:ℝ) := by exact_mod_cast p
  have h : 128≤(n:ℝ)^14 := by
    apply le_trans _ (pow_le_pow_left₀ (by norm_num) b 14)
    norm_num
  exact (mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ n^6)).trans_eq (by rw [←pow_add])

theorem margin (F : Ticketed S g n i t) (w : n^4*T ≤ T^9*3^(4*(F.B+(11*S+251)))) :
    262144*(n:ℝ)^4*T≤((T:ℝ)^9*faultCap)*3^(4*(F.B+(11*S+251))+12-700) := by
  have j : 262144*n^4*T ≤ T^9*faultCap*3^(4*(F.B+(11*S+251))+12-700) := by
    rw [Nat.mul_assoc]
    refine (Nat.mul_le_mul (by decide : 262144 ≤ 3^12) w).trans ?_
    unfold faultCap
    rw [Nat.mul_left_comm,←pow_add,Nat.mul_assoc (T^9),←pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  exact_mod_cast j

variable (tune : Accuracy S L t D) (fine : 46≤D)
    (share : Proportions r L i) (e : IID (r.cell F.s (k+3)) μ)
include tune fine share e

theorem exception_prob (p : 2≤n) (v : Abundant r g A n)
    (len : T ≤ n) (many : 1≤T) (w : n^4*T ≤ T^9*3^(4*(F.B+(11*S+251)))) :
    262144*(n:ℝ)^4*T*μ.prob F.excess≤(T:ℝ)^9*faultCap ∧
      128*(n:ℝ)^5*T*μ.prob (shortfall A)≤(T:ℝ)^9*faultCap := by
  constructor
  · have t := mul_le_mul (F.margin w) (excess_prob tune fine share e) (μ.prob_pos _) (by positivity)
    rw [mul_one_div,mul_div_cancel_right₀ _ (by positivity)] at t
    exact t
  have scale : 128*(n:ℝ)^5*T ≤ (n:ℝ)^20 := by
    refine le_trans ?_ (short_scale p)
    rw [show (6:ℕ)=5+1 by decide,pow_succ (n:ℝ) 5,←mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast len) (by positivity)
  exact (mul_le_mul_of_nonneg_right scale (μ.prob_pos (shortfall A))).trans
    ((e.short_prob v).trans (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast many)) cap_pos))

end Ticketed
end
end Barrier.Lift.Growth
