import Search.F0.Lab75
import Search.F0.Node5

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.all false

namespace SuperpermLowerBounds
namespace Auto
namespace F0

/-- The six states behind the first row. -/
noncomputable def roots : ℕ → N := pick dead dead dead dead a17613 a18593

/-- The search from the start word. -/
theorem top : rowS (pick dead dead dead dead a17613 a18593) 0 6 0 63 Cert.wsT 0 = true := by root - - - - p1906 p27714

theorem rootsS : S 0 1 5 0 0 dead ∧ S 0 1 4 0 0 dead ∧ S 0 1 3 0 0 dead ∧ S 0 1 2 0 0 dead ∧ S 0 1 1 0 0 a17613 ∧ S 0 1 0 0 0 a18593 :=
  ⟨nowS _ _ _ _ _ (by decide +kernel), nowS _ _ _ _ _ (by decide +kernel), nowS _ _ _ _ _ (by decide +kernel), nowS _ _ _ _ _ (by decide +kernel), s149233, s182420⟩

end F0
end Auto
end SuperpermLowerBounds
