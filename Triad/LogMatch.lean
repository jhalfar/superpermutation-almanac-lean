import Triad.Extremal
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Explicit bounds on the optimal rejection probability in ordinary logarithms. -/
namespace OrderedTurn
open Triad Triad.Walk
open Filter Topology
noncomputable section

def probability (t : ℕ) (c : Color) : ℝ := ((missed t c).card:ℝ)/3^t

theorem harm_log_lower (k : ℕ) : Real.log (k+1:ℝ) ≤ harm k := by
  induction k
  case zero => simp [harm]
  case succ k ih =>
    have e := Real.log_le_sub_one_of_pos (show (0:ℝ)<((k+1:ℝ)+1)/(k+1:ℝ) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at e
    rw [harm,Nat.cast_succ]
    have p : ((k+1:ℝ)+1)/(k+1:ℝ) - 1 = 1/(k+1:ℝ) := by field_simp; ring
    linarith

theorem harm_log_upper (k : ℕ) (u : 1 ≤ k) : harm k ≤ Real.log (k:ℝ)+1 := by
  induction k,u using Nat.le_induction
  case base => norm_num [harm]
  case succ k u ih =>
    have e := Real.log_le_sub_one_of_pos (show (0:ℝ)<(k:ℝ)/(k+1:ℝ) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at e
    rw [harm,Nat.cast_succ]
    have p : (k:ℝ)/(k+1:ℝ) - 1 = -(1/(k+1:ℝ)) := by field_simp; ring
    linarith

theorem log_cost (t : ℕ) (u : 1 ≤ t) (c : Color) :
    3 ≤ probability t c * (Real.log t + 7) ∧ probability t c * (Real.log t + 1) ≤ 3 := by
  have p := harmonic_bounds t c
  have pos : 0 ≤ probability t c := by unfold probability; positivity
  constructor
  · have g := harm_nonneg ((t+2)/3)
    have l := (div_le_iff₀ (show 0 < harm ((t+2)/3)+6 by linarith)).mp p.1
    have e := harm_log_upper ((t+2)/3) (by omega)
    have j : ((↑((t+2)/3):ℝ)) ≤ t := by exact_mod_cast (show (t+2)/3 ≤ t by omega)
    have a : 0 < (↑((t+2)/3):ℝ) := by exact_mod_cast (show 0<(t+2)/3 by omega)
    exact l.trans (mul_le_mul_of_nonneg_left (by linarith [Real.log_le_log a j]) pos)
  have g := harm_nonneg (t/3)
  have h := (le_div_iff₀ (show 0 < harm (t/3)+3 by linarith)).mp p.2
  have e : (t:ℝ) ≤ 3*((↑(t/3):ℝ)+1) := by exact_mod_cast (show t ≤ 3*(t/3+1) by omega)
  have y := Real.log_le_log (by positivity) e
  rw [Real.log_mul (by positivity) (by positivity)] at y
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith [harm_log_lower (t/3),Real.log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num)]) pos) h

theorem estimate (t : ℕ) (u : 2 ≤ t) (c : Color) :
    3 - 21 / Real.log t ≤ Real.log t * probability t c ∧ Real.log t * probability t c ≤ 3 := by
  obtain ⟨l,r⟩ := log_cost t (by omega) c
  have pos : 0 ≤ probability t c := by unfold probability; positivity
  have b : Real.log t * probability t c ≤ 3 := by linarith
  have h := Real.log_pos (show (1:ℝ) < t by exact_mod_cast u)
  have f : 7 * probability t c ≤ 21 / Real.log t := by
    rw [le_div_iff₀ h]
    linarith
  exact ⟨by linarith,b⟩

theorem limit (c : Color) :
    Tendsto (fun t : ℕ => Real.log t * probability t c) atTop (𝓝 3) := by
  have l : Tendsto (fun t : ℕ => Real.log t) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have p := ((tendsto_const_nhds (x:=(21:ℝ))).div_atTop l).const_sub 3
  rw [sub_zero] at p
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' p tendsto_const_nhds
  · exact (eventually_ge_atTop 2).mono fun _ h => (estimate _ h c).1
  exact (eventually_ge_atTop 2).mono fun _ h => (estimate _ h c).2

def rate (r : Rule t) (c : Color) : ℝ := ((waiting r c).card:ℝ)/3^t

theorem rate_best (t : ℕ) (c : Color) : rate (pantone t) c = probability t c := by
  rw [rate,best]
  rfl

theorem limit_rule (c : Color) :
    Tendsto (fun t : ℕ => Real.log t * rate (pantone t) c) atTop (𝓝 3) := by
  simp only [rate_best]
  exact limit c

theorem barrier (c : Color) (a : ℝ) (p : a < 3) :
    ∀ᶠ t : ℕ in atTop, ∀ r : Rule t, a < Real.log t * rate r c := by
  have u := (limit c).eventually (lt_mem_nhds p)
  filter_upwards [u,eventually_ge_atTop 2] with t q h r
  have v := dominates r c
  rw [best] at v
  apply lt_of_lt_of_le q
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card v) (by positivity)) (Real.log_pos (by exact_mod_cast h)).le

end
end OrderedTurn

#print axioms OrderedTurn.barrier

#print axioms OrderedTurn.limit_rule
