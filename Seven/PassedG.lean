import Seven.RimReady
import Seven.Joint
import Seven.RimG0
import Seven.RimG1
import Seven.RimG7
import Seven.RimG28
import Seven.RimG49
import Seven.RimG70

namespace SuperpermLowerBounds.Seven
open Djokovic Mixed T5901J

theorem passG (hT : KS.TableT) (hK : K16.TheoremK16) (last : K16.T2win 32 39) :
    K16.T2lo 40 47 20 :=
  giveG hT hK last (nextG
    (parts (f := rimLow LO20j 40 20)
      rimG_0_1 rimG_1_7 rimG_7_28 rimG_28_49 rimG_49_70 rimG_70_91))

end SuperpermLowerBounds.Seven
