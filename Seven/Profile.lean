import Seven.Base
import LowerBounds.K16Tables

namespace SuperpermLowerBounds.Seven.Diagram

theorem inc : ∀ {i j : Int}, i ≤ j → compare i ≤ compare j := by
  intro i j h
  unfold compare angle
  repeat' first | omega | split

def profile : Scale := ⟨12,5,0,compare,inc,by decide⟩

end SuperpermLowerBounds.Seven.Diagram
