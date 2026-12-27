import Search.F1.Top
import Search.F1.RecC
import Cert.Cap

namespace SuperpermLowerBounds
namespace Auto
namespace F1

open Cert

theorem sound : ∀ j, j < 6 → S 0 1 (5 - j) 0 0 (roots j) := kids6 (P := fun j c => S 0 1 (5 - j) 0 0 c) rootsS.1 rootsS.2.1 rootsS.2.2.1 rootsS.2.2.2.1 rootsS.2.2.2.2.1 rootsS.2.2.2.2.2

/-- **F1: every sequence with 1 link of weight 4 and at most 78 holes has at most `P_1` rows**, by the kernel. -/
theorem cap (hlow : ∀ j, j < 1 → PS.SeqCapLt 7 j (PS.capF T5899.Ptabs j) (78 + 1)) : PS.SeqCapLt 7 1 (PS.capF T5899.Ptabs 1) (78 + 1) := by
  rw [← capT_eq] at hlow ⊢
  exact seqCap_of_auto (P := capT) (rl := rl) (A := 2) (R := 133) (C := 79) wfacts rfl rfl (by decide) hp
    hlow (seqCapLt_zero' _ _ _) sound top

end F1
end Auto
end SuperpermLowerBounds
