import Search.F2.Lab28
import Search.F2.Node0

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.all false

namespace SuperpermLowerBounds
namespace Auto
namespace F2

/-- The six states behind the first row. -/
noncomputable def roots : ℕ → N := pick dead dead dead dead a16399 a18398

/-- The search from the start word. -/
theorem top : rowS (pick dead dead dead dead a16399 a18398) 0 6 0 63 Cert.wsT 0 = true := by root - - - - p124 p2742

theorem rootsS : S 0 1 5 0 0 dead ∧ S 0 1 4 0 0 dead ∧ S 0 1 3 0 0 dead ∧ S 0 1 2 0 0 dead ∧ S 0 1 1 0 0 a16399 ∧ S 0 1 0 0 0 a18398 :=
  ⟨nowS _ _ _ _ _ (by decide +kernel), nowS _ _ _ _ _ (by decide +kernel), nowS _ _ _ _ _ (by decide +kernel), nowS _ _ _ _ _ (by decide +kernel), s49878, s63409⟩

end F2
end Auto
end SuperpermLowerBounds
