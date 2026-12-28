import FlashReady

namespace SuperpermLowerBounds.Seven.Ports.Flash
open PS (TRow linksT holesT IsSeq)
open KS (RuleK codeF)
open Braid (Charge Earlier)

theorem paid_tail {P : ℕ → ℕ → ℕ} {s lo hi : ℕ} (before : 0 < s → Earlier P s lo hi)
    {x : TRow} {L : List TRow} {fN fS : ℕ → ℕ → ℕ → ℤ}
    {cut : ℕ → ℕ → ℕ → ℤ → ℤ → Bool}
    (hL : IsSeq 7 (x::L)) (tag : ∀ t ∈ x::L, t.1 ≤ 1) (ne : x.2 ≠ [])
    (rule : RuleK 7 (codeF P s lo hi) fN fS cut 0 1 (6-x.2.length) 0 0 L) :
    Charge (6-x.2.length) (x.2.getLast ne) L := by
  by_cases positive : 0 < s
  · exact Braid.paid_tail (before positive) hL tag ne rule
  have terminalCode : codeF P s lo hi (linksT (x::L)) (x::L).length (holesT 7 (x::L)) = 1 := by
    simpa [linksT,PS.holesT_cons, Nat.add_comm] using terminal L rule
  have none : linksT (x::L) = 0 := by
    unfold codeF at terminalCode
    split at terminalCode
    · rename_i h
      simp [KS.kBad] at h
      omega
    split_ifs at terminalCode <;> contradiction
  have a : Toll.Stable (x::L) := by
    intro M _ _ _ _ t
    omega
  have b : Toll.Divide.Stable (x::L) := by
    intro M _ _ _ _ t
    omega
  have c : Toll.DropFour.Stable (x::L) := by
    intro M _ _ _ _ t
    omega
  exact ⟨Toll.safe_tail (U:=[]) (x:=x) (V:=L) hL tag a ne,
    Toll.Divide.safe_tail (U:=[]) (x:=x) (V:=L) hL tag b ne,
    Toll.DropFour.safe_tail (U:=[]) (x:=x) (V:=L) hL tag c ne⟩

end SuperpermLowerBounds.Seven.Ports.Flash
