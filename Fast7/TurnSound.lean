import Fast7.Turn
import Fast7.TrimSound
import Fast7.Slide

/-! The geometric witness proof follows Seven.Sound and the original
K16Sound of Jakub Halfar (Apache 2.0). Rigid witnesses have no
removable row, even after shifting a class through a light seam.
The optional table is a cache for the six successive class indices. -/

namespace SuperpermLowerBounds.Seven.Ports
open Diagram
open PS (TRow Enc MInv LinkK PCont IsSeq relabSeq marks0)
open S (PermW WLink DoorEq Sub)
open KS (walkG fK RuleK KAlong)
open K16 (jsM jsM_bit NoJS NoJSAlong)

variable {enc : List ℕ → ℕ} {ci nxt : ℕ → ℕ} {s3 s4 : ℕ → List ℕ} {jl : List ℕ}
  {st : ℕ} {U : Model} {G : Machine} {js u : Bool} {fg nt tp : ℕ}

theorem right_bit (E : Enc 7 enc ci nxt s3 s4 jl st)
    {last v : List ℕ} {prev e m j : ℕ} (hl : PermW 7 last) (hv : PermW 7 v)
    (bound : j ≤ 5)
    (ban : e = 0 → prev ≤ 4 → prev = 0 ∨ j = 3 → ¬ last ~r back v)
    (b : jsM js ci (ci (nxt (enc last))) (enc v) m / 2^j % 2 = 1) :
    filterMask ci nxt (shape ci nxt) js prev e (enc last) m (enc v) / 2^j % 2 = 1 := by
  let r := jsM js ci (ci (nxt (enc last))) (enc v) m
  have bit : r.testBit j = true := by simpa [r,Nat.testBit_eq_decide_div_mod_eq] using b
  unfold filterMask trimRight
  split
  · rename_i h
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,shape] at h
    obtain ⟨hb,t⟩ := enc_back E hv
    have same := E.ci_inj last _ hl hb (h.2.trans (congrArg ci t))
    have no : ¬ (prev = 0 ∨ j = 3) := fun c => ban h.1.1 h.1.2 c same
    have k : Nat.testBit 55 j = true := by
      have l : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 5 := by omega
      rcases l with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [ite_eq_right (by simp; omega)]
    have ok : (r &&& 55).testBit j = true := by rw [Nat.testBit_and,bit,k]; rfl
    simpa [Nat.testBit_eq_decide_div_mod_eq,r] using ok
  exact b

section

variable (ci nxt : ℕ → ℕ) (s3 s4 : ℕ → List ℕ)
  (u : Bool) (code : Array Line) (js : Bool) (fg nt tp : ℕ)

end

end SuperpermLowerBounds.Seven.Ports
