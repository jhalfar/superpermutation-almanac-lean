import Cert.RingSpec
import Cert.WCheck
import Cert.WOC.P0
import Cert.WOC.P1
import Cert.WOC.P2
import Cert.WOC.P3
import Cert.WOC.P4
import Cert.WOC.P5
import Cert.WOC.P6
import Cert.WOC.P7
import Cert.WOC.P8
import Cert.WOC.P9
import Cert.WOC.P10
import Cert.WOC.P11
import Cert.WOC.P12
import Cert.WOC.P13
import Cert.WOC.P14
import Cert.WOC.P15
import Cert.WOC.P16
import Cert.WOC.P17
import Cert.WOC.P18
import Cert.WOC.P19

/-! The rows `orbT` of all 5,040 words are checked: the jumps of FF read them. -/

set_option maxHeartbeats 0

namespace SuperpermLowerBounds
namespace Cert

theorem pO_all : ∀ i, i < 5040 → pO i = true := by
  intro i hi
  by_cases h0 : i < 252
  · exact allIdx_spec 252 po0 i (by omega) (by omega)
  by_cases h1 : i < 504
  · exact allIdx_spec 252 po1 i (by omega) (by omega)
  by_cases h2 : i < 756
  · exact allIdx_spec 252 po2 i (by omega) (by omega)
  by_cases h3 : i < 1008
  · exact allIdx_spec 252 po3 i (by omega) (by omega)
  by_cases h4 : i < 1260
  · exact allIdx_spec 252 po4 i (by omega) (by omega)
  by_cases h5 : i < 1512
  · exact allIdx_spec 252 po5 i (by omega) (by omega)
  by_cases h6 : i < 1764
  · exact allIdx_spec 252 po6 i (by omega) (by omega)
  by_cases h7 : i < 2016
  · exact allIdx_spec 252 po7 i (by omega) (by omega)
  by_cases h8 : i < 2268
  · exact allIdx_spec 252 po8 i (by omega) (by omega)
  by_cases h9 : i < 2520
  · exact allIdx_spec 252 po9 i (by omega) (by omega)
  by_cases h10 : i < 2772
  · exact allIdx_spec 252 po10 i (by omega) (by omega)
  by_cases h11 : i < 3024
  · exact allIdx_spec 252 po11 i (by omega) (by omega)
  by_cases h12 : i < 3276
  · exact allIdx_spec 252 po12 i (by omega) (by omega)
  by_cases h13 : i < 3528
  · exact allIdx_spec 252 po13 i (by omega) (by omega)
  by_cases h14 : i < 3780
  · exact allIdx_spec 252 po14 i (by omega) (by omega)
  by_cases h15 : i < 4032
  · exact allIdx_spec 252 po15 i (by omega) (by omega)
  by_cases h16 : i < 4284
  · exact allIdx_spec 252 po16 i (by omega) (by omega)
  by_cases h17 : i < 4536
  · exact allIdx_spec 252 po17 i (by omega) (by omega)
  by_cases h18 : i < 4788
  · exact allIdx_spec 252 po18 i (by omega) (by omega)
  exact allIdx_spec 252 po19 i (by omega) (by omega)

end Cert
end SuperpermLowerBounds
