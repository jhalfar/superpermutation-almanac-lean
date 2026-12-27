import Search.F0.Top
import Search.F0.RecC
import Cert.Cap

namespace SuperpermLowerBounds
namespace Auto
namespace F0

open Cert

theorem sound : ∀ j, j < 6 → S 0 1 (5 - j) 0 0 (roots j) := kids6 (P := fun j c => S 0 1 (5 - j) 0 0 c) rootsS.1 rootsS.2.1 rootsS.2.2.1 rootsS.2.2.2.1 rootsS.2.2.2.2.1 rootsS.2.2.2.2.2

/-- **F0: every sequence with 0 links of weight 4 and at most 84 holes has at most `P_0` rows**, by the kernel. -/
theorem cap : PS.SeqCapLt 7 0 (PS.capF T5899.Ptabs 0) (84 + 1) := by
  rw [← capT_eq]
  exact seqCap_of_auto (P := capT) (rl := rl) (A := 1) (R := 134) (C := 85) wfacts rfl rfl (by decide) hp
    (fun j hj => absurd hj (Nat.not_lt_zero j)) (seqCapLt_zero' _ _ _) sound top

end F0
end Auto
end SuperpermLowerBounds
