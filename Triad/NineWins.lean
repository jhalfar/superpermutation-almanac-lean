-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.ActualTape

/-! A lower tail bound for the number of good depths. Use a ninth of the
per-depth failure bound for the weight of each success. The tenth
power removes the logarithm from the resulting price. -/
namespace Barrier.Sampling
noncomputable section
open Finset
open scoped Classical
variable {ι α β γ : Type} {p : Lottery α} {q : Lottery β} {μ : Lottery (ι → α)}
  {S T : Finset ι} {i j : ι} {x y : ι → α}

theorem digits_nine {m d k : ℕ} (a : 10*(m+48*k)≤459*d) :
    10^d*3^(m+48*k)≤(3:ℕ)^(48*d) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 10≠0)).mp
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,Nat.mul_comm d 10,pow_mul 10 10]
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 10^10≤3^21) d)).trans ?_
  rw [←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem trim {P : ℝ} {d m k : ℕ}
    (h : P*(1/3^48)^k≤(10*(1/3^48))^d) (e : 10*(m+48*k)≤459*d) :
    P≤1/3^m := by
  rw [div_pow,one_pow,mul_one_div,mul_one_div,div_pow,←pow_mul,←pow_mul,
    div_le_div_iff₀ (by positivity) (by positivity)] at h
  have v : (10:ℝ)^d*3^(m+48*k) ≤ 3^(48*d) := by exact_mod_cast digits_nine e
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<3^(48*d))
  rw [one_mul,mul_right_comm]
  refine (mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ)≤3^m)).trans ?_
  rw [mul_assoc,←pow_add,add_comm]
  exact v

theorem bernoulli {P r : ℝ} (u : 0≤P) (v : P≤1) (a : 0≤r)
    (h : 1-P≤9*r) : 0≤1+(r-1)*P ∧ 1+(r-1)*P≤10*r := by
  constructor <;> nlinarith

theorem IID.nine (a : IID p μ) (s : Finset β) (E : β → (ι → α) → Prop)
    {f : β → Finset ι} (u : ∀ i∈s, Uses (f i) (E i)) (v : (↑s : Set β).PairwiseDisjoint f)
    {D m k : ℕ} (fine : 46≤D) (b : ∀ i∈s, μ.prob (fun x => ¬E i x)≤1/3^D)
    (d : 10*(m+48*k)≤459*s.card) :
    μ.prob (fun x => (s.filter (fun i => E i x)).card < k+1)≤1/3^m := by
  let r : ℝ := 1/3^48
  have r0 : 0≤r := by unfold r; positivity
  have r1 : r≤1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have discount : (1:ℝ)/3^D ≤ 9*r := by
    refine le_trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤3) fine)) ?_
    unfold r
    norm_num
  have h := weighted μ (fun x => (s.filter (fun i => E i x)).card < k+1)
    (fun x => r^(s.filter (fun i => E i x)).card) (b:=r^k)
    (fun _ => pow_nonneg r0 _) (fun x t => pow_le_pow_of_le_one r0 r1 (by omega))
  rw [a.moment r u v] at h
  have q (i) (e : i∈s) := bernoulli (μ.prob_pos (E i)) (μ.prob_le (E i)) r0
    (by rw [←μ.complement];exact (b _ e).trans discount)
  exact trim (h.trans (prod_upper _ _ (fun i e => (q i e).1) (fun i e => (q i e).2))) d

end
end Barrier.Sampling
