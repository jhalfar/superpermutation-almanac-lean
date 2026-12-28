import Seven.Frame
import Seven.Sound
import Seven.Profile
namespace SuperpermLowerBounds.Seven
open Diagram T5901 K16
open PS (capF SeqCapLt)

theorem smallSteps {s hi : ℕ} (a : hi + 6*s ≤ 96)
    (init : 0 ≤ previous profile ⟨capF D16tab,s,0,hi⟩ 0 0 0)
    (h : execute profile 7 D16tab s 0 hi true 1 1000000 150 8 71 0 71 = false) :
    FloorSeed s (hi+1) := by
  intro low
  refine Diagram.cap profile D16tab s 0 hi true 150 8 71 (by decide)
    (by decide) (by decide) init ?_ (lowE s hi low a) ?_
  · intro j hj
    exact ⟨1,1000000,0,71,Nat.zero_le j,hj,h⟩
  · intro L _ _ _ hl
    exact absurd hl (Nat.not_lt_zero _)

theorem getSeeds
    (h0 : execute profile 7 D16tab 0 0 65 true 1 1000000 150 8 71 0 71 = false)
    (h1 : execute profile 7 D16tab 1 0 55 true 1 1000000 150 8 71 0 71 = false)
    (h2 : execute profile 7 D16tab 2 0 51 true 1 1000000 150 8 71 0 71 = false)
    (h3 : execute profile 7 D16tab 3 0 48 true 1 1000000 150 8 71 0 71 = false)
    (h4 : execute profile 7 D16tab 4 0 41 true 1 1000000 150 8 71 0 71 = false) :
    Seeds := by
  constructor
  · exact smallSteps (by decide) (by decide +kernel) h0
  · exact smallSteps (by decide) (by decide +kernel) h1
  · exact smallSteps (by decide) (by decide +kernel) h2
  · exact smallSteps (by decide) (by decide +kernel) h3
  · exact smallSteps (by decide) (by decide +kernel) h4
end SuperpermLowerBounds.Seven
