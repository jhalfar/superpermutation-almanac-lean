import Seven.WindowUnion
import Seven.Joint
import Seven.J1Upperp0
import Seven.J1Upperp1
import Seven.J1Upperp7
import Seven.J1Upperp28
import Seven.J1Upperp49
import Seven.J1Upperp70
import Seven.J2Upperp0
import Seven.J2Upperp1
import Seven.J2Upperp7
import Seven.J2Upperp28
import Seven.J2Upperp49
import Seven.J2Upperp70
import Seven.J3Upperp0
import Seven.J3Upperp1
import Seven.J3Upperp7
import Seven.J3Upperp28
import Seven.J3Upperp49
import Seven.J3Upperp70

namespace SuperpermLowerBounds.Seven.Paid
open T5901J T5901 PS J16 J15 Mixed
set_option maxHeartbeats 3200000

theorem coveredJ1Upper : Cov 91 (upperTest 56 63 25 [(0,9,13),(0,15,7)]) :=
  Djokovic.parts (f := upperTest 56 63 25 [(0,9,13),(0,15,7)])
    doneJ1Upper_0_1 doneJ1Upper_1_7 doneJ1Upper_7_28 doneJ1Upper_28_49 doneJ1Upper_49_70 doneJ1Upper_70_91

theorem coveredJ2Upper : Cov 91 (upperTest 64 69 28 [(0,9,13),(0,15,7)]) :=
  Djokovic.parts (f := upperTest 64 69 28 [(0,9,13),(0,15,7)])
    doneJ2Upper_0_1 doneJ2Upper_1_7 doneJ2Upper_7_28 doneJ2Upper_28_49 doneJ2Upper_49_70 doneJ2Upper_70_91

theorem coveredJ3Upper : Cov 91 (upperTest 70 89 31 [(0,9,13),(0,15,7)]) :=
  Djokovic.parts (f := upperTest 70 89 31 [(0,9,13),(0,15,7)])
    doneJ3Upper_0_1 doneJ3Upper_1_7 doneJ3Upper_7_28 doneJ3Upper_28_49 doneJ3Upper_49_70 doneJ3Upper_70_91

end SuperpermLowerBounds.Seven.Paid
