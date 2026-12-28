import Seven.MiddleCover
import Seven.JoinTail
import Seven.Middle0
import Seven.Middle12
import Seven.Middle24
import Seven.Middle36
import Seven.Middle48
import Seven.Middle60
import Seven.Middle72
import Seven.Middle84
import Seven.Middle96

namespace SuperpermLowerBounds.Seven
open T5901J J16

theorem sevenChecked : MiddleRuns :=
  ⟨seven_0_12,
    seven_12_24,
    seven_24_36,
    seven_36_48,
    seven_48_60,
    seven_60_72,
    seven_72_84,
    seven_84_96,
    seven_96_105⟩

theorem fourClasses (hT : KS.TableT) (hK : K16.TheoremK16) (hRX : Seven.LimitedRX) :
    K16.T6 ∧ T7r ∧ K16.T8 ∧ K16.T9 :=
  ⟨(tailClasses hT hK hRX).1, middleBound hT hK sevenChecked, (tailClasses hT hK hRX).2⟩

end SuperpermLowerBounds.Seven
