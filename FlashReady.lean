import FlashGrant
import BraidEarlier

/- An open interface for certificate replay. It suffices to exclude a
   normalized first row and a precompiled arithmetic path. -/
namespace SuperpermLowerBounds.Seven.Ports.Flash
open Diagram
open Hinge (Visible)
open Braid (Calm starts actions mode)
open PS (TRow Enc MInv LinkK PCont IsSeq relabSeq marks0)
open S (PermW WLink DoorEq Sub)
open KS (walkG fK RuleK KAlong)
open K16 (jsM jsM_bit NoJS NoJSAlong)

variable {enc : List ℕ → ℕ} {ci nxt key : ℕ → ℕ} {s3 s4 : ℕ → List ℕ} {jl : List ℕ}
    {st sz fuel : ℕ} {js u : Bool} {fg nt tp : ℕ} {code : Array Line}

theorem lookup_eq (n : ℕ) (f : ℕ → Choices) :
    lookup n f = fun q => choose (f q) := by
  funext q prev m
  simp only [lookup]
  split
  · simp [fill]
  rfl

end SuperpermLowerBounds.Seven.Ports.Flash
