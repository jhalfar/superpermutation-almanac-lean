import TollRows
import Divide

namespace SuperpermLowerBounds.Seven.Ports.Toll.Divide
open S (PermW WLink)
open PS (TRow linksT holesT)
open KS (RuleK codeF)

def joins (a b : Nat) : Bool :=
  PS.ovlF (16 ^ (7-1) - 1) (16 ^ (7-3)) (16 ^ 3) a b

def skip (key : Nat → Nat) (source target : Bool) (x y : Nat) : Bool :=
  source && joins (S.rotl 7 (key x) 1) (key y) ||
  target && joins (key x) (S.rotl 7 (key y) 6)

variable {enc : List ℕ → ℕ} {key : ℕ → ℕ}

theorem admission (keys : Codes enc key) {u v : List ℕ} (hu : PermW 7 u) (hv : PermW 7 v)
    {source target : Bool}
    (a : source = true → ¬ WLink 7 3 (u.rotate 1) v)
    (b : target = true → ¬ WLink 7 3 u (v.rotate 6)) :
    ¬ skip key source target (enc u) (enc v) = true := by
  intro hit
  unfold skip joins at hit
  rw [keys u hu, keys v hv, S.rotl_code 7 u hu.2.1 (hu.lt16 (by decide)) 1 (by decide),
    S.rotl_code 7 v hv.2.1 (hv.lt16 (by decide)) 6 (by decide)] at hit
  rcases Bool.or_eq_true_iff.mp hit with l|r
  · have g := Bool.and_eq_true_iff.mp l
    exact a g.1 (wlink_of_ovlF (by decide) (by decide) (by decide) (hu.rotate 1) hv g.2)
  have g := Bool.and_eq_true_iff.mp r
  exact b g.1 (wlink_of_ovlF (by decide) (by decide) (by decide) hu (hv.rotate 6) g.2)

def Prior (P : ℕ → ℕ → ℕ) (s lo hi : ℕ) : Prop :=
  PS.SeqCapLt 7 (s-1) (P (s-1)) (hi+7) ∧
  ∀ d, lo ≤ d → d ≤ hi → P (s-1) (d+6) ≤ P s d + 1

theorem established {P : ℕ → ℕ → ℕ} {s lo hi : ℕ} (before : Prior P s lo hi)
    {x : TRow} {L : List TRow} {fN fS : ℕ → ℕ → ℕ → ℤ}
    {cut : ℕ → ℕ → ℕ → ℤ → ℤ → Bool}
    (rule : RuleK 7 (codeF P s lo hi) fN fS cut 0 1 (6-x.2.length) 0 0 L) :
    Stable (x::L) := by
  have a := terminal L rule
  have b : codeF P s lo hi (linksT (x::L)) (x::L).length (holesT 7 (x::L)) = 1 := by
    simpa [linksT,PS.holesT_cons, Nat.add_comm] using a
  unfold codeF at b
  split at b
  · rename_i c
    simp [KS.kBad] at c
    exact fromEarlier before.1 before.2 c.1.1.1 c.1.1.2 c.1.2 c.2
  split_ifs at b <;> contradiction

end SuperpermLowerBounds.Seven.Ports.Toll.Divide
