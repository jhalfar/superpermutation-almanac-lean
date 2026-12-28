import Fast7.Trim
import Fast7.Wheel

/-! The geometric witness proof follows Seven.Sound and the original
K16Sound of Jakub Halfar (Apache 2.0). The additional premise After
rules out the length-five transitions removed by screen. -/

namespace SuperpermLowerBounds.Seven.Ports
open Diagram

theorem light_bit {prev j : ℕ} (a : Action) (lt : j ≤ 5) (ne : j ≠ 4)
    (last : prev ≠ 1) (b : (a.mask / 2^j) % 2 = 1) :
    ((screen prev a).mask / 2^j) % 2 = 1 := by
  have hb : a.mask.testBit j = true := by simpa [Nat.testBit_eq_decide_div_mod_eq] using b
  have hc : Nat.testBit 47 j = true := by
    have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 5 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
  have ok : (a.mask &&& 47).testBit j = true := by rw [Nat.testBit_and,hb,hc]; rfl
  simpa [screen,last,Nat.testBit_eq_decide_div_mod_eq] using ok

theorem step_bit {l : Line} {prev j e : ℕ} (lt : j ≤ 5)
    (old : (l.act e).mask / 2^j % 2 = 1) (p : prev = 1 → e = 1)
    (n : j + 1 = 5 → e = 1) :
    (action l prev e).mask / 2^j % 2 = 1 := by
  by_cases a : e = 0
  · subst e
    exact light_bit _ lt (by omega) (by omega) old
  simpa [action, Line.act, a] using old

open PS (TRow Enc MInv LinkK PCont IsSeq relabSeq marks0)
open S (PermW WLink DoorEq Sub)
open KS (walkG fK RuleK KAlong)
open K16 (stepJ stepJ_sub stepJ_found jsM jsM_bit NoJS NoJSAlong)

section

variable (ci nxt : ℕ → ℕ) (s3 s4 : ℕ → List ℕ)
  (kb : ℕ) (code : Array Line) (js : Bool) (fg nt tp : ℕ)

end
variable {k : ℕ} {enc : List ℕ → ℕ} {ci nxt : ℕ → ℕ} {s3 s4 : ℕ → List ℕ} {jl : List ℕ}
  {st : ℕ} {U : Model} {G : Machine} {js : Bool} {fg nt tp : ℕ}

end SuperpermLowerBounds.Seven.Ports
