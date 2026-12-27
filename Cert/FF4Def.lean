import Cert.PEngine
import Cert.W
import Cert.WO
import LowerBounds.PSearch
import LowerBounds.PTables
import LowerBounds.PTables

/-! The search of FF4 for the kernel (generated). -/

namespace SuperpermLowerBounds
namespace Cert
namespace FF4

noncomputable section

/-- The search below a prefix. -/
abbrev G := pgoC (PS.profBad [(31, 14), (31, 14), (34, 16), (34, 16)]) PS.noRule (PS.profKeepN T5899.Mtab [(31, 14), (31, 14), (34, 16), (34, 16)]) PS.noRule (PS.profKeepJ [(31, 14), (31, 14), (34, 16), (34, 16)]) true wrecT orbT

end

end FF4
end Cert
end SuperpermLowerBounds
