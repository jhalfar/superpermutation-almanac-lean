import Seven.Joint
import Seven.MeritReady
import Seven.Profit5p0
import Seven.Profit5p1
import Seven.Profit5p7
import Seven.Profit5p28
import Seven.Profit5p49
import Seven.Profit5p70

namespace SuperpermLowerBounds.Seven.Paid
open T5901J T5901 PS J16 J15 Mixed
set_option maxHeartbeats 3200000

theorem coveredProfit5 : Cov 91 (ranked5 [(0,9,13),(0,15,7)]) :=
  Djokovic.parts (f := ranked5 [(0,9,13),(0,15,7)])
    doneProfit5_0_1 doneProfit5_1_7 doneProfit5_7_28 doneProfit5_28_49 doneProfit5_49_70 doneProfit5_70_91

end SuperpermLowerBounds.Seven.Paid
