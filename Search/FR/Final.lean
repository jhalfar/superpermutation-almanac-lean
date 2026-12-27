import Search.FR.Top
import Search.FR.RecC

namespace SuperpermLowerBounds
namespace Auto
namespace FR

open Cert

theorem sound : ∀ j, j < 6 → S 1 (5 - j) (roots j) := kids6 (P := fun j c => S 1 (5 - j) c) rootsS.1 rootsS.2.1 rootsS.2.2.1 rootsS.2.2.2.1 rootsS.2.2.2.2.1 rootsS.2.2.2.2.2

/-- **FR: a ring with at least two rows and at most 77 holes has at most `PRtab` rows**, by the kernel. -/
theorem cap (hM : PS.SeqCapLt 7 0 (fun x => T5899.Mtab.getD x 0) (77 + 1)) :
    PS.RingCapT 7 (fun x => T5899.PRtab.getD x 0) 77 :=
  ringCapT_of_auto wfacts (rBadG_eq hp) (rKeepG_eq hp) hM sound top

end FR
end Auto
end SuperpermLowerBounds
