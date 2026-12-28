import Seven.PartCover
import Seven.RideScalar
import Seven.CyclicUpperBand0_1
import Seven.CyclicUpperBand1_2
import Seven.CyclicUpperBand2_26
import Seven.CyclicUpperBand26_27
import Seven.CyclicUpperBand27_28
import Seven.CyclicUpperBand28_29
import Seven.CyclicUpperBand29_39
import Seven.CyclicUpperBand39_40
import Seven.CyclicUpperBand40_62
import Seven.CyclicUpperBand62_63
import Seven.CyclicUpperBand63_67
import Seven.CyclicUpperBand67_68
import Seven.CyclicUpperBand68_91

namespace SuperpermLowerBounds.Seven.Paid
open T5901J T5901 Mixed

/-- All 91 parts of the upper half of window 16-23, each closed by the search named in its module. -/
theorem upperB : ThreeCov 91 (upperScalar 16 23 10 [(0,9,13),(0,15,7)]) (rideUpper 16 23 10 [(0,9,13),(0,15,7)]) (cyclicUpper [(0,9,13),(0,15,7)]) := by
  have z : Upto 0 (upperScalar 16 23 10 [(0,9,13),(0,15,7)]) (rideUpper 16 23 10 [(0,9,13),(0,15,7)]) (cyclicUpper [(0,9,13),(0,15,7)]) := Upto.zero _ _ _
  exact (z
    |>.fuse cyclicUpper_0_1
    |>.fuse cyclicUpper_1_2
    |>.fuse cyclicUpper_2_26
    |>.fuse cyclicUpper_26_27
    |>.fuse cyclicUpper_27_28
    |>.fuse cyclicUpper_28_29
    |>.fuse cyclicUpper_29_39
    |>.fuse cyclicUpper_39_40
    |>.fuse cyclicUpper_40_62
    |>.fuse cyclicUpper_62_63
    |>.fuse cyclicUpper_63_67
    |>.fuse cyclicUpper_67_68
    |>.fuse cyclicUpper_68_91)

end SuperpermLowerBounds.Seven.Paid
