import Seven.Prefix
import Seven.FuseScalar
import Seven.RideScalar
import ThirdReady
import Seven.FareGate23
import Seven.FareGate67
import Seven.NineResult
import Seven.RimBand0_1
import Seven.RimBand1_2
import Seven.RimBand2_3
import Seven.RimBand3_6
import Seven.RimBand6_8
import Seven.RimBand8_12
import Seven.RimBand12_18
import Seven.RimBand18_30
import Seven.RimBand30_59

namespace SuperpermLowerBounds.Seven.Dual
open J15

theorem upperWord : Cov 59 upper :=
  Prefix.add (Prefix.add (Prefix.add (Prefix.add (Prefix.add (Prefix.add (Prefix.add (Prefix.add (Prefix.add (Prefix.start upper) doneRimBand_0_1) doneRimBand_1_2) doneRimBand_2_3) doneRimBand_3_6) doneRimBand_6_8) doneRimBand_8_12) doneRimBand_12_18) doneRimBand_18_30) doneRimBand_30_59

theorem thirdAfterFare (h : Cov 91 fare) :
    KS.TableT → K16.TheoremK16 → LimitedRX → Paid.Third :=
  t3 h doneNine upperWord

end SuperpermLowerBounds.Seven.Dual
