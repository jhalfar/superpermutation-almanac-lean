import Triad.BillPool
import Triad.LocalSupply

-- At an occupied site only one residue can erase its entire population.
namespace Barrier.Lift
noncomputable section
open scoped Classical
open Finset Gap
variable {α Z : Type} {g k N : ℕ}

theorem Test.force {Q : Gap.Test α (Fin g)} {U : Gaps α g} {u : Fin g}
    (p : 0<population U u) (h : Q.corrected U u=0) :
    population U u=1 ∧ Q.lab.check Q.digit (emptyAt U u)=Q.residue := by
  have b : Q.gap U=some u := by
    by_contra hn
    rw [Gap.Test.corrected,ite_eq_right hn] at h
    omega
  rw [Gap.Test.corrected,ite_eq_left b] at h
  have n : population U u=1 := by omega
  refine ⟨n,?_⟩
  have r : Q.restores U u := by
    unfold Gap.Test.gap at b
    split at b
    · rename_i e
      exact Option.some.inj b ▸ Classical.choose_spec e
    contradiction
  obtain ⟨x,V,d,w⟩ := r
  obtain ⟨z,f⟩ := List.length_eq_one_iff.mp n
  exact (single_unique f d).2 ▸ w

theorem Played.erasure (J : Played α g k Z) (e : (N:ℤ)≤J.rule.lab.size) : J.deal.erases N := by
  intro U u
  by_cases z : population U u=0
  · simp [z]
  by_cases m : population U u=1
  · obtain ⟨x,h⟩ := List.length_eq_one_iff.mp m
    let s : Local α g := ⟨emptyAt U u,x⟩
    have d : J.deal.p.prob (J.deal.blank U u) ≤ 1/(J.rule.residues.card:ℝ) := by
      rw [←J.residue_prob s]
      apply Lottery.prob_mono
      intro r b
      have t := (Test.force (Nat.pos_of_ne_zero z) b).2
      let y := ((Lottery.all Bits).both J.constants).defaultOf
      change (J.guides r y.1 y.2).rule.lab.check (J.guides r y.1 y.2).rule.digit
        (emptyAt U u)=(J.guides r y.1 y.2).goal.residue at t
      erw [J.common r y.1 y.2,J.goal r y.1 y.2] at t
      exact t.symm
    have t : N≤J.rule.residues.card := by
      have r := Rule.card J.size
      unfold Labels.modulus at r
      omega
    have pz : (0:ℝ)<J.rule.residues.card := by exact_mod_cast card_pos.mpr (Rule.room J.size)
    rw [m,Nat.cast_one,mul_one]
    have v := (le_div_iff₀ pz).mp d
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast t) (J.deal.p.prob_pos _)).trans v
  have no (r : J.deal.A) : ¬J.deal.blank U u r := fun b =>
    m (Test.force (Nat.pos_of_ne_zero z) b).1
  simp only [Lottery.prob,flag,ite_eq_right (no _),Lottery.const,mul_zero,zero_le_one]

end
end Barrier.Lift
