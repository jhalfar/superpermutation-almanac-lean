import Fast7.TurnSound

/- Split the arithmetic trajectory from its geometric implementation.
   The trace extends all the way to a bad line, even with no fuel left.
   The geometry is allowed to stop earlier. -/
namespace SuperpermLowerBounds.Seven.Ports
open Diagram
open PS (TRow PCont)
open KS (RuleK KAlong fK)

inductive Planned (enc : List ℕ → ℕ) (code : Array Line) (fg nt tp : ℕ) :
    ℕ → ℕ → ℕ → List ℕ → List TRow → Prop where
  | hit {f i p q ts} (inside : i < code.size) (now : code[i]!.bad = true) :
      Planned enc code fg nt tp f i p q ts
  | move {f i p q k v R ts} (inside : i < code.size)
      (gate : f = 0 ∨ f-1 ≠ fg ∨ (enc q + 8192*code[i]!.d) % nt = tp)
      (tag : k ≤ 1) (length : R.length ≤ 5)
      (allow : (action code[i]! p k).mask / 2^R.length % 2 = 1)
      (later : Planned enc code fg nt tp (f-1) (action code[i]! p k).dest[5-R.length]!
        (5-R.length) ((v::R).getLast (List.cons_ne_nil _ _)) ts) :
      Planned enc code fg nt tp f i p q ((k,v::R)::ts)

variable {enc : List ℕ → ℕ} {U : Model} {G : Machine} {fg nt tp : ℕ}

theorem planned (hv : valid G U 6 = true) {rest : List TRow} {fuel t r d : ℕ} {m M : ℤ}
    {last : List ℕ} {used : List (List ℕ)} {i prev : ℕ}
    (hcont : PCont 7 last used rest)
    (halong : KAlong 7 enc U.raw U.light U.heavy U.cut fg nt tp fuel t r d m M last rest)
    (hrule : RuleK 7 U.raw U.light U.heavy U.cut t r d m M rest)
    (after : After prev rest) (hm : m ≤ 0) (hp : 0 ≤ M)
    (hcov : G.coversAt i (point t r d m M) = true) :
    Planned enc G.code fg nt tp fuel i prev last rest := by
  induction rest generalizing fuel t r d m M last used i prev with
  | nil =>
      apply Planned.hit
      · simp only [Machine.coversAt,Bool.and_eq_true,decide_eq_true_eq] at hcov
        exact hcov.1.1
      exact Diagram.hit hv hcov hrule
  | cons row rest ih =>
      have inside : i < G.code.size := by
        simp only [Machine.coversAt,Bool.and_eq_true,decide_eq_true_eq] at hcov
        exact hcov.1.1
      by_cases hb : G.code[i]!.bad = true
      · exact Planned.hit inside hb
      rcases row with ⟨kd,Q⟩
      cases Q
      · exact hcont.elim
      rename_i v R
      obtain ⟨hR,_,_,_,_,_,cont⟩ := hcont
      simp only [RuleK] at hrule
      obtain ⟨tag,hcode,hcut,rule⟩ := hrule
      rw [List.length_cons,show 7-1-(R.length+1) = 7-2-R.length by omega] at rule
      have hc := can_of_cut (U:=U) hm hp hcode hcut
      have hl := live_of_rule (by omega) (by omega) rule
      rw [← child_eq U hm hp] at hl
      have ha := advance hv hcov hb tag (j:=R.length) (by omega) hc (by
        rw [show 6-1-R.length = 7-2-R.length by omega]
        exact hl)
      dsimp only at ha
      rw [show 6-1-R.length = 7-2-R.length by omega, child_eq U hm hp] at ha
      have short : (prev = 1 → kd = 1) ∧ (R.length+1 = 5 → kd = 1) ∧ After (5-R.length) rest := by
        simpa only [After,List.length_cons,show 6-(R.length+1) = 5-R.length by omega] using after
      have gate : fuel = 0 ∨ fuel-1 ≠ fg ∨ (enc last + 8192*G.code[i]!.d) % nt = tp := by
        cases fuel with
        | zero => exact .inl rfl
        | succ f =>
            rw [depth hv hcov]
            exact .inr halong.2.2.2.1
      refine Planned.move inside gate tag hR (step_bit hR ha.1 short.1 short.2.1) ?_
      apply ih cont _ rule short.2.2 (by omega) (by omega)
      · simp only [action,Line.act] at ha ⊢
        split_ifs at ha ⊢ <;> exact ha.2
      cases fuel
      · trivial
      exact halong.2.2.2.2.2

end SuperpermLowerBounds.Seven.Ports
