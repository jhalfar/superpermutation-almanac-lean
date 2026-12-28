import BraidGrant
import HingeReady

/- An open interface for certificate replay. It suffices to exclude a
   normalized first row and a precompiled arithmetic path. -/
namespace SuperpermLowerBounds.Seven.Ports.Braid
open Diagram
open Hinge (Own Visible row_owns)
open PS (TRow Enc MInv LinkK PCont IsSeq relabSeq marks0)
open S (PermW WLink DoorEq Sub)
open KS (walkG fK RuleK KAlong)
open K16 (jsM jsM_bit NoJS NoJSAlong)

def Calm (enc : List ℕ → ℕ) (code : Array Line) (js : Bool) (fuel fg nt tp : ℕ) : Prop :=
  ∀ (R : List (List ℕ)) (rest : List TRow),
    let first := List.range' 1 7 :: R
    let last := first.getLast (List.cons_ne_nil _ _)
    R.length ≤ 5 → (∀ w ∈ first, PermW 7 w) →
    first.IsChain (DoorEq 7) → first.Pairwise (fun a b => ¬ a ~r b) →
    PCont 7 last first rest → (js = true → NoJSAlong 7 last rest) →
    Clear (5-R.length) last rest →
    Charge (5-R.length) last rest →
    Planned enc code fg nt tp fuel (5-R.length) (5-R.length) last rest → False

variable {enc : List ℕ → ℕ} {ci nxt key : ℕ → ℕ} {s3 s4 : ℕ → List ℕ} {jl : List ℕ}
    {st sz fuel : ℕ} {js u : Bool} {fg nt tp : ℕ} {code : Array Line}

theorem selectPlans_eq (n : ℕ) (f : ℕ → ℕ → Pack) :
    selectPlans n f = fun q p => f q (mode p) := by
  funext q prev
  simp only [selectPlans]
  split
  · simp only [fillPlans,Array.getElem_ofFn]
    simp only [mode]
    split_ifs <;> rfl
  rfl

end SuperpermLowerBounds.Seven.Ports.Braid
