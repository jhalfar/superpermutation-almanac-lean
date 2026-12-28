import Seven.PartCover
import Seven.RideScalar
import Seven.CyclicUpperCBand0_2
import Seven.CyclicUpperCBand2_4
import Seven.CyclicUpperCBand4_5
import Seven.CyclicUpperCBand5_6
import Seven.CyclicUpperCBand6_9
import Seven.CyclicUpperCBand9_13
import Seven.CyclicUpperCBand13_17
import Seven.CyclicUpperCBand17_21
import Seven.CyclicUpperCBand21_25
import Seven.CyclicUpperCBand25_29
import Seven.CyclicUpperCBand29_33
import Seven.CyclicUpperCBand33_37
import Seven.CyclicUpperCBand37_41
import Seven.CyclicUpperCBand41_45
import Seven.CyclicUpperCBand45_49
import Seven.CyclicUpperCBand49_52
import Seven.CyclicUpperCBand52_55
import Seven.CyclicUpperCBand55_58
import Seven.CyclicUpperCBand58_61
import Seven.CyclicUpperCBand61_64
import Seven.CyclicUpperCBand64_67
import Seven.CyclicUpperCBand67_75
import Seven.CyclicUpperCBand75_91

namespace SuperpermLowerBounds.Seven.Paid
open T5901J T5901 Mixed

/-- All 91 parts of the upper half of window 24-31, each closed by the search named in its module. -/
theorem upperC : ThreeCov 91 (upperScalar 24 31 13 [(0,9,13),(0,15,7)]) (rideUpper 24 31 13 [(0,9,13),(0,15,7)]) (cyclicHigh 24 31 13 [(0,9,13),(0,15,7)]) := by
  have z : Upto 0 (upperScalar 24 31 13 [(0,9,13),(0,15,7)]) (rideUpper 24 31 13 [(0,9,13),(0,15,7)]) (cyclicHigh 24 31 13 [(0,9,13),(0,15,7)]) := Upto.zero _ _ _
  exact (z
    |>.fuse cyclicUpperC_0_2
    |>.fuse cyclicUpperC_2_4
    |>.fuse cyclicUpperC_4_5
    |>.fuse cyclicUpperC_5_6
    |>.fuse cyclicUpperC_6_9
    |>.fuse cyclicUpperC_9_13
    |>.fuse cyclicUpperC_13_17
    |>.fuse cyclicUpperC_17_21
    |>.fuse cyclicUpperC_21_25
    |>.fuse cyclicUpperC_25_29
    |>.fuse cyclicUpperC_29_33
    |>.fuse cyclicUpperC_33_37
    |>.fuse cyclicUpperC_37_41
    |>.fuse cyclicUpperC_41_45
    |>.fuse cyclicUpperC_45_49
    |>.fuse cyclicUpperC_49_52
    |>.fuse cyclicUpperC_52_55
    |>.fuse cyclicUpperC_55_58
    |>.fuse cyclicUpperC_58_61
    |>.fuse cyclicUpperC_61_64
    |>.fuse cyclicUpperC_64_67
    |>.fuse cyclicUpperC_67_75
    |>.fuse cyclicUpperC_75_91)

end SuperpermLowerBounds.Seven.Paid
