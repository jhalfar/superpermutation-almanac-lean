import BraidReady

namespace SuperpermLowerBounds.Seven.Ports.Braid
open PS (TRow linksT holesT IsSeq)
open KS (RuleK codeF)

def Earlier (P : ℕ → ℕ → ℕ) (s lo hi : ℕ) : Prop :=
  PS.SeqCapLt 7 (s-1) (P (s-1)) (hi+7) ∧
  ∀ d, lo ≤ d → d ≤ hi →
    P (s-1) (d+5) ≤ P s d ∧ P (s-1) (d+6) ≤ P s d + 1 ∧ P (s-1) (d-2) < P s d

theorem established {P : ℕ → ℕ → ℕ} {s lo hi : ℕ} (before : Earlier P s lo hi)
    {x : TRow} {L : List TRow} {fN fS : ℕ → ℕ → ℕ → ℤ}
    {cut : ℕ → ℕ → ℕ → ℤ → ℤ → Bool}
    (rule : RuleK 7 (codeF P s lo hi) fN fS cut 0 1 (6-x.2.length) 0 0 L) :
    Toll.Stable (x::L) ∧ Toll.Divide.Stable (x::L) ∧ Toll.DropFour.Stable (x::L) := by
  have a := terminal L rule
  have b : codeF P s lo hi (linksT (x::L)) (x::L).length (holesT 7 (x::L)) = 1 := by
    simpa [linksT,PS.holesT_cons, Nat.add_comm] using a
  unfold codeF at b
  split at b
  · rename_i c
    simp [KS.kBad] at c
    have low : PS.SeqCapLt 7 (s-1) (P (s-1)) (hi+6) :=
      fun M ok tags count holes => before.1 M ok tags count (by omega)
    have early : PS.SeqCapLt 7 (s-1) (P (s-1)) (hi+1) :=
      fun M ok tags count holes => before.1 M ok tags count (by omega)
    refine ⟨Toll.fromEarlier low ?_ c.1.1.1 c.1.1.2 c.1.2 c.2,
      Toll.Divide.fromEarlier before.1 ?_ c.1.1.1 c.1.1.2 c.1.2 c.2,
      Toll.DropFour.fromEarlier early ?_ c.1.1.1 c.1.1.2 c.1.2 c.2⟩
    · exact fun d hl hu => (before.2 d hl hu).1
    · exact fun d hl hu => (before.2 d hl hu).2.1
    exact fun d hl hu => (before.2 d hl hu).2.2
  split_ifs at b <;> contradiction
theorem paid_tail {P : ℕ → ℕ → ℕ} {s lo hi : ℕ} (before : Earlier P s lo hi)
    {x : TRow} {L : List TRow} {fN fS : ℕ → ℕ → ℕ → ℤ}
    {cut : ℕ → ℕ → ℕ → ℤ → ℤ → Bool}
    (hL : IsSeq 7 (x::L)) (tag : ∀ t ∈ x::L, t.1 ≤ 1) (ne : x.2 ≠ [])
    (rule : RuleK 7 (codeF P s lo hi) fN fS cut 0 1 (6-x.2.length) 0 0 L) :
    Charge (6-x.2.length) (x.2.getLast ne) L := by
  obtain ⟨a,b,c⟩ := established before rule
  exact ⟨Toll.safe_tail (U:=[]) (x:=x) (V:=L) hL tag a ne,
    Toll.Divide.safe_tail (U:=[]) (x:=x) (V:=L) hL tag b ne,
    Toll.DropFour.safe_tail (U:=[]) (x:=x) (V:=L) hL tag c ne⟩

theorem calm_of_silent {enc : List ℕ → ℕ} {code : Array Diagram.Line} {js : Bool}
    {fuel fg nt tp : ℕ} (h : Silent enc code js fuel fg nt tp) :
    Calm enc code js fuel fg nt tp := by
  intro R rows
  dsimp only
  intro len words doors cl cont no clear _
  exact h R rows len words doors cl cont no clear

end SuperpermLowerBounds.Seven.Ports.Braid
