import Seven.LastCover
import Seven.LastEight
import Seven.LastNine
import Seven.JoinSix

namespace SuperpermLowerBounds.Seven
open T5901J J16

theorem tailClasses (hT : KS.TableT) (hK : K16.TheoremK16) (hRX : Seven.LimitedRX) :
    K16.T6 ∧ K16.T8 ∧ K16.T9 :=
  ⟨sixClass hT hK hRX, boundEight hT hK hRX doneEight, boundNine hT hK hRX doneNine⟩

end SuperpermLowerBounds.Seven
