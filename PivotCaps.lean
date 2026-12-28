import PivotReady
import LowerBounds.K16Tables

namespace SuperpermLowerBounds.Seven.Ports.Train
open Diagram T5901
open PS (SeqCapLt capF)

def limits (P : ℕ → ℕ → ℕ) (s lo hi : ℕ) : Bool :=
  checkAll (fun d => decide <| lo ≤ d+1 →
    P s d < P s (d+1) ∧ P (s-1) d < P s (d+1) ∧
    (5 ≤ d → P s (d-5) + 5 ≤ P s (d+1))) hi

theorem limits_sound {P : ℕ → ℕ → ℕ} {s lo hi : ℕ}
    (h : limits P s lo hi = true) : Slope P s lo hi ∧ Wide P s lo hi := by
  have cmp : ∀ d : ℕ, lo ≤ d+1 → d+1 ≤ hi →
      P s d < P s (d+1) ∧ P (s-1) d < P s (d+1) ∧
      (5 ≤ d → P s (d-5) + 5 ≤ P s (d+1)) := by
    intro d hd hu
    exact of_decide_eq_true (checkAll_get (i:=d) h (by omega)) hd
  refine ⟨?_,?_⟩
  · intro d hd hu
    exact ⟨(cmp d hd hu).1,(cmp d hd hu).2.1⟩
  intro d hd hu
  have z := (cmp (d+5) hd hu).2.2 (by omega)
  simpa only [Nat.add_sub_cancel] using z

end SuperpermLowerBounds.Seven.Ports.Train
