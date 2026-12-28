import Seven.WindowUnion
import Seven.Joint
import Seven.J1Lowerp0
import Seven.J1Lowerp1
import Seven.J1Lowerp7
import Seven.J1Lowerp28
import Seven.J1Lowerp49
import Seven.J1Lowerp70
import Seven.J2Lowerp0
import Seven.J2Lowerp1
import Seven.J2Lowerp7
import Seven.J2Lowerp28
import Seven.J2Lowerp49
import Seven.J2Lowerp70
import Seven.J3Lowerp0
import Seven.J3Lowerp1
import Seven.J3Lowerp7
import Seven.J3Lowerp28
import Seven.J3Lowerp49
import Seven.J3Lowerp70

namespace SuperpermLowerBounds.Seven.Paid
open T5901J T5901 PS J16 J15 Mixed
set_option maxHeartbeats 3200000

theorem coveredJ1Lower : Cov 91 (lowerTest 56 63 25 [(0,9,13),(0,15,7)]) :=
  Djokovic.parts (f := lowerTest 56 63 25 [(0,9,13),(0,15,7)])
    doneJ1Lower_0_1 doneJ1Lower_1_7 doneJ1Lower_7_28 doneJ1Lower_28_49 doneJ1Lower_49_70 doneJ1Lower_70_91

theorem coveredJ2Lower : Cov 91 (lowerTest 64 69 28 [(0,9,13),(0,15,7)]) :=
  Djokovic.parts (f := lowerTest 64 69 28 [(0,9,13),(0,15,7)])
    doneJ2Lower_0_1 doneJ2Lower_1_7 doneJ2Lower_7_28 doneJ2Lower_28_49 doneJ2Lower_49_70 doneJ2Lower_70_91

theorem coveredJ3Lower : Cov 91 (lowerTest 70 89 31 [(0,9,13),(0,15,7)]) :=
  Djokovic.parts (f := lowerTest 70 89 31 [(0,9,13),(0,15,7)])
    doneJ3Lower_0_1 doneJ3Lower_1_7 doneJ3Lower_7_28 doneJ3Lower_28_49 doneJ3Lower_49_70 doneJ3Lower_70_91

end SuperpermLowerBounds.Seven.Paid
