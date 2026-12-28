import Seven.Sound
import Seven.Profile

namespace SuperpermLowerBounds.Seven.Diagram

open T5901

theorem singleCap (P : List (List ℕ)) (s LO hi nt ds : ℕ) (hn : 0 < nt)
    (init : 0 ≤ previous profile ⟨PS.capF P,s,LO+1,hi⟩ 0 0 0)
    (h : execute profile 7 P s (LO+1) hi true 1 1000000 150 ds nt 0 nt = false) :
    K16.FRow P s LO hi := by
  refine cap profile P s (LO+1) hi true 150 ds nt (by decide) (by decide) hn init ?_
  intro tp ht
  exact ⟨1,1000000,0,nt,Nat.zero_le _,ht,h⟩

theorem s10W96 (h : execute profile 7 Utab10 10 36 36 true 1 1000000 150 0 1 0 1 = false) :
    K16.K10 := by
  exact singleCap Utab10 10 35 36 1 0 (by decide) (by decide +kernel) h

theorem s9W96 (h : execute profile 7 Utab9 9 36 42 true 1 1000000 150 0 1 0 1 = false) :
    K16.K9 := by
  exact singleCap Utab9 9 35 42 1 0 (by decide) (by decide +kernel) h

end SuperpermLowerBounds.Seven.Diagram
