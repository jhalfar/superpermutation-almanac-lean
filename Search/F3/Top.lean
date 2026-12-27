import Search.F3.Lab21
import Search.F3.Node0

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.all false

namespace SuperpermLowerBounds
namespace Auto
namespace F3

/-- The six states behind the first row. -/
noncomputable def roots : ℕ → N := pick dead dead dead dead a11168 a13828

/-- The search from the start word. -/
theorem top : rowS (pick dead dead dead dead a11168 a13828) 0 6 0 63 Cert.wsT 0 = true := by root - - - - p94 p1680

theorem rootsS : S 0 1 5 0 0 dead ∧ S 0 1 4 0 0 dead ∧ S 0 1 3 0 0 dead ∧ S 0 1 2 0 0 dead ∧ S 0 1 1 0 0 a11168 ∧ S 0 1 0 0 0 a13828 :=
  ⟨nowS _ _ _ _ _ (by decide +kernel), nowS _ _ _ _ _ (by decide +kernel), nowS _ _ _ _ _ (by decide +kernel), nowS _ _ _ _ _ (by decide +kernel), s34347, s47027⟩

end F3
end Auto
end SuperpermLowerBounds
