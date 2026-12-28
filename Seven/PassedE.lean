import Seven.RimReady
import Seven.Joint
import Seven.RimE0
import Seven.RimE1
import Seven.RimE7
import Seven.RimE28
import Seven.RimE49
import Seven.RimE70

namespace SuperpermLowerBounds.Seven
open Djokovic Mixed T5901J

theorem passE (hT : KS.TableT) (hK : K16.TheoremK16) (last : K16.T2win 24 31) :
    K16.T2lo 32 39 17 :=
  giveE hT hK last (nextE
    (parts (f := rimLow LO17j 32 17)
      rimE_0_1 rimE_1_7 rimE_7_28 rimE_28_49 rimE_49_70 rimE_70_91))

end SuperpermLowerBounds.Seven
