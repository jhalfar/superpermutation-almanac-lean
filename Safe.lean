import Planned

namespace SuperpermLowerBounds.Seven.Ports.Train
open PS (TRow)

def Safe : ℕ → List TRow → Prop
  | _, [] => True
  | j, t::ts => (t.1 = 0 → j < 4) ∧ Safe (if t.1 = 0 ∧ t.2.length = 6 then j+1 else 0) ts

theorem relabel {R : List TRow} {j : ℕ} (p : Safe j R) (v : List ℕ) :
    Safe j (PS.relabSeq v R) := by
  induction R generalizing j
  · trivial
  rename_i a t ih
  simp only [PS.relabSeq,List.map_cons,List.length_map,Safe] at p ⊢
  exact ⟨p.1,ih p.2⟩

end SuperpermLowerBounds.Seven.Ports.Train
