import Seven.WindowUnion
import Seven.Joint
import Seven.JsFourthp0
import Seven.JsFourthp1
import Seven.JsFourthp7
import Seven.JsFourthp28
import Seven.JsFourthp49
import Seven.JsFourthp70

namespace SuperpermLowerBounds.Seven.Paid
open T5901J T5901 PS J16 J15 Mixed
set_option maxHeartbeats 3200000

theorem coveredJsFourth : Cov 91 (fourth [(0,9,13),(0,15,7)]) :=
  Djokovic.parts (f := fourth [(0,9,13),(0,15,7)])
    doneJsFourth_0_1 doneJsFourth_1_7 doneJsFourth_7_28 doneJsFourth_28_49 doneJsFourth_49_70 doneJsFourth_70_91

end SuperpermLowerBounds.Seven.Paid
