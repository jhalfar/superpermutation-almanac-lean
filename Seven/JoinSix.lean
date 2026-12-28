import Seven.SixCover
import Seven.Six0
import Seven.Six1
import Seven.Six2
import Seven.Six32
import Seven.Six96
import Seven.Six160
import Seven.Six224
import Seven.Six288
import Seven.Six352
import Seven.Six416
import Seven.Six480
import Seven.Six544
import Seven.Six608
import Seven.Six672
import Seven.Six736
import Seven.Six800
import Seven.Six864
import Seven.Six928
import Seven.Six992
import Seven.Six1056
import Seven.Six1120

namespace SuperpermLowerBounds.Seven
open T5901J J16

theorem sixRunsChecked : SixRuns :=
  ⟨six_0_1, six_1_2, six_2_32, six_32_96,
   six_96_160, six_160_224, six_224_288, six_288_352,
   six_352_416, six_416_480, six_480_544, six_544_608,
   six_608_672, six_672_736, six_736_800, six_800_864,
   six_864_928, six_928_992, six_992_1056, six_1056_1120,
   six_1120_1155⟩

theorem sixClass (hT : KS.TableT) (hK : K16.TheoremK16) (hRX : Seven.LimitedRX) : K16.T6 :=
  sixBound hT hK hRX sixRunsChecked

end SuperpermLowerBounds.Seven
