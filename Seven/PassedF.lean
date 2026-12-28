import Seven.Joint
import Seven.JsF0
import Seven.JsF1
import Seven.JsF7
import Seven.JsF28
import Seven.JsF49
import Seven.JsF70

namespace SuperpermLowerBounds.Seven
open Djokovic

theorem passF (hK : K16.TheoremK16) (rx : LimitedRX) :
    K16.T2up 40 47 20 :=
  close_high (by decide) (by decide) (by decide) (by decide) hK rx
    (parts (f := tightHigh 40 47 20)
      jsF_0_1 jsF_1_7 jsF_7_28 jsF_28_49 jsF_49_70 jsF_70_91)

end SuperpermLowerBounds.Seven
