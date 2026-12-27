import Search.F2.Top
import Search.F2.RecC
import Cert.Cap

namespace SuperpermLowerBounds
namespace Auto
namespace F2

open Cert

theorem sound : ∀ j, j < 6 → S 0 1 (5 - j) 0 0 (roots j) := kids6 (P := fun j c => S 0 1 (5 - j) 0 0 c) rootsS.1 rootsS.2.1 rootsS.2.2.1 rootsS.2.2.2.1 rootsS.2.2.2.2.1 rootsS.2.2.2.2.2

/-- **F2: every sequence with 2 links of weight 4 and at most 72 holes has at most `P_2` rows**, by the kernel. -/
theorem cap (hlow : ∀ j, j < 2 → PS.SeqCapLt 7 j (PS.capF T5899.Ptabs j) (72 + 1)) : PS.SeqCapLt 7 2 (PS.capF T5899.Ptabs 2) (72 + 1) := by
  rw [← capT_eq] at hlow ⊢
  exact seqCap_of_auto (P := capT) (rl := rl) (A := 3) (R := 132) (C := 73) wfacts rfl rfl (by decide) hp
    hlow (seqCapLt_zero' _ _ _) sound top

end F2
end Auto
end SuperpermLowerBounds
