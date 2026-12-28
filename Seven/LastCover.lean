import Seven.SixCover
import Seven.LastTwo

namespace SuperpermLowerBounds.Seven
open T5901J J16

theorem checkEight (h : lastEight = false) :
    J16.Ev DRj [(1,0,0),(1,0,0),(1,0,0),(0,0,65)] rT8 66 65 2 := by
  refine ⟨400,[],by simp,?_⟩
  apply covStep (m := 0) (n := 1)
  · exact covBase _
  · exact h

theorem boundEight (hT : KS.TableT) (hK : K16.TheoremK16) (hRX : Seven.LimitedRX)
    (h : lastEight = false) : K16.T8 := by
  exact J16.T8_of hT hK hRX (checkEight h)

theorem checkNine (h : lastNine = false) :
    J16.Ev DRj [(1,0,0),(0,8,68),(0,8,68),(0,8,68),(0,8,68)] rT9 64 68 4 := by
  refine ⟨400,[],by simp,?_⟩
  apply covStep (m := 0) (n := 1)
  · exact covBase _
  · exact h

theorem boundNine (hT : KS.TableT) (hK : K16.TheoremK16) (hRX : Seven.LimitedRX)
    (h : lastNine = false) : K16.T9 := by
  exact J16.T9_of hT hK hRX (checkNine h)

end SuperpermLowerBounds.Seven
