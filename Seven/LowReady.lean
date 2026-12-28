import Seven.JointPlan
import Seven.LowWindows

namespace SuperpermLowerBounds.Seven.Mixed
open T5901J J16 J15

set_option maxHeartbeats 3200000

theorem lowI (h : Cov 91 (lowTest LO22j 48 23)) :
    FastEv LO22j [(8,0,0),(0,48,55)] (rT2lo 23) 46 89 1 := by
  refine ⟨lowOptions 23, 256, lowGates, true, ?_, h⟩
  decide +kernel

end SuperpermLowerBounds.Seven.Mixed
