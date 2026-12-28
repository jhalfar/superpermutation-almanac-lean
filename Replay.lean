import Planned
import Fast7.Packed

/- An open interface for certificate replay. It suffices to exclude a
   normalized first row and a precompiled arithmetic path. -/
namespace SuperpermLowerBounds.Seven.Ports
open Diagram
open PS (TRow Enc MInv LinkK PCont IsSeq relabSeq marks0)
open S (PermW WLink DoorEq Sub)
open KS (walkG fK RuleK KAlong)
open K16 (jsM jsM_bit NoJS NoJSAlong)

def Silent (enc : List ℕ → ℕ) (code : Array Line) (js : Bool) (fuel fg nt tp : ℕ) : Prop :=
  ∀ (R : List (List ℕ)) (rest : List TRow),
    let first := List.range' 1 7 :: R
    let last := first.getLast (List.cons_ne_nil _ _)
    R.length ≤ 5 → (∀ w ∈ first, PermW 7 w) →
    first.IsChain (DoorEq 7) → first.Pairwise (fun a b => ¬ a ~r b) →
    PCont 7 last first rest → (js = true → NoJSAlong 7 last rest) →
    Clear (5-R.length) last rest →
    Planned enc code fg nt tp fuel (5-R.length) (5-R.length) last rest → False

variable {enc : List ℕ → ℕ} {ci nxt : ℕ → ℕ} {s3 s4 : ℕ → List ℕ} {jl : List ℕ}
    {st sz fuel : ℕ} {js u : Bool} {fg nt tp : ℕ} {code : Array Line}

end SuperpermLowerBounds.Seven.Ports
