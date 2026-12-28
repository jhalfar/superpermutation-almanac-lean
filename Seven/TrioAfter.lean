import Seven.BankProgress
import Seven.TrioAdaptive
import Seven.HighB
import Seven.LowB

namespace SuperpermLowerBounds.Seven.Prefix
open J15 Paid

/-- Every T1 gate can be closed by any of three checked pruning rules. -/
theorem afterTrio (rest : FlexibleCoverTrio)
    (k0 : K16.K0) (k1 : K16.K1) (k2 : K16.K2) (k3 : K16.K3) (k4 : K16.K4) :
    ∀ w : List (Fin 7), SuperpermutationBounds.Covers w → 5901 ≤ w.length := by
  apply Open7.finish
  refine ⟨k0,k1,k2,k3,k4,?_,?_⟩
  · exact fun _ k _ => readyAdaptiveTrio k rest
  · exact fun t k rx => readySlopeB t k (fullTable t) (closeA t k rx)
      upperB lowerB

end SuperpermLowerBounds.Seven.Prefix
