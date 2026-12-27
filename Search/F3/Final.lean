import Search.F3.Top
import Search.F3.RecC
import Cert.Cap

namespace SuperpermLowerBounds
namespace Auto
namespace F3

open Cert

theorem sound : ∀ j, j < 6 → S 0 1 (5 - j) 0 0 (roots j) := kids6 (P := fun j c => S 0 1 (5 - j) 0 0 c) rootsS.1 rootsS.2.1 rootsS.2.2.1 rootsS.2.2.2.1 rootsS.2.2.2.2.1 rootsS.2.2.2.2.2

/-- **F3: every sequence with 3 links of weight 4 and at most 66 holes has at most `P_3` rows**, by the kernel. -/
theorem cap (hlow : ∀ j, j < 3 → PS.SeqCapLt 7 j (PS.capF T5899.Ptabs j) (66 + 1)) : PS.SeqCapLt 7 3 (PS.capF T5899.Ptabs 3) (66 + 1) := by
  rw [← capT_eq] at hlow ⊢
  exact seqCap_of_auto (P := capT) (rl := rl) (A := 4) (R := 131) (C := 67) wfacts rfl rfl (by decide) hp
    hlow (seqCapLt_zero' _ _ _) sound top

end F3
end Auto
end SuperpermLowerBounds
