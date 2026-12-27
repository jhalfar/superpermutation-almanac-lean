import Search.FR.Lab2
import Search.FR.Node1

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.all false

namespace SuperpermLowerBounds
namespace Auto
namespace FR

/-- The six states behind the first row. -/
noncomputable def roots : ℕ → N := pick dead dead dead dead dead a4570

/-- The search from the start word. -/
theorem top : rowS (pick dead dead dead dead dead a4570) 0 6 0 63 Cert.wsT 0 = true := by root - - - - - p8758

theorem rootsS : S 1 5 dead ∧ S 1 4 dead ∧ S 1 3 dead ∧ S 1 2 dead ∧ S 1 1 dead ∧ S 1 0 a4570 :=
  ⟨nowS _ _ (by decide +kernel), nowS _ _ (by decide +kernel), nowS _ _ (by decide +kernel), nowS _ _ (by decide +kernel), nowS _ _ (by decide +kernel), s5200⟩

end FR
end Auto
end SuperpermLowerBounds
