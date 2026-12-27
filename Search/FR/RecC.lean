import Auto.RingRule
import Search.FR.Rec

set_option maxHeartbeats 0

namespace SuperpermLowerBounds
namespace Auto
namespace FR

open Cert

theorem rc0 : allIdx (fun r => allIdx (fun d => ringChkG row 77 r d) 0 78) 0 9 = true := by decide +kernel

theorem rc9 : allIdx (fun r => allIdx (fun d => ringChkG row 77 r d) 0 78) 9 9 = true := by decide +kernel

theorem rc18 : allIdx (fun r => allIdx (fun d => ringChkG row 77 r d) 0 78) 18 9 = true := by decide +kernel

theorem rc27 : allIdx (fun r => allIdx (fun d => ringChkG row 77 r d) 0 78) 27 9 = true := by decide +kernel

theorem rc36 : allIdx (fun r => allIdx (fun d => ringChkG row 77 r d) 0 78) 36 9 = true := by decide +kernel

theorem rc45 : allIdx (fun r => allIdx (fun d => ringChkG row 77 r d) 0 78) 45 9 = true := by decide +kernel

theorem rc54 : allIdx (fun r => allIdx (fun d => ringChkG row 77 r d) 0 78) 54 9 = true := by decide +kernel

theorem rc63 : allIdx (fun r => allIdx (fun d => ringChkG row 77 r d) 0 78) 63 9 = true := by decide +kernel

theorem rc72 : allIdx (fun r => allIdx (fun d => ringChkG row 77 r d) 0 78) 72 9 = true := by decide +kernel

theorem rc81 : allIdx (fun r => allIdx (fun d => ringChkG row 77 r d) 0 78) 81 9 = true := by decide +kernel

theorem rc90 : allIdx (fun r => allIdx (fun d => ringChkG row 77 r d) 0 78) 90 9 = true := by decide +kernel

theorem rc99 : allIdx (fun r => allIdx (fun d => ringChkG row 77 r d) 0 78) 99 9 = true := by decide +kernel

theorem rc108 : allIdx (fun r => allIdx (fun d => ringChkG row 77 r d) 0 78) 108 9 = true := by decide +kernel

theorem rc117 : allIdx (fun r => allIdx (fun d => ringChkG row 77 r d) 0 78) 117 9 = true := by decide +kernel

theorem rc126 : allIdx (fun r => allIdx (fun d => ringChkG row 77 r d) 0 78) 126 9 = true := by decide +kernel

theorem hp : ∀ r d, r < 135 → d ≤ 77 → ringChkG row 77 r d = true := by
  intro r d hr hd
  by_cases h0 : 0 ≤ r ∧ r < 9
  · exact grid_spec' rc0 r (by omega) (by omega) d (by omega)
  by_cases h9 : 9 ≤ r ∧ r < 18
  · exact grid_spec' rc9 r (by omega) (by omega) d (by omega)
  by_cases h18 : 18 ≤ r ∧ r < 27
  · exact grid_spec' rc18 r (by omega) (by omega) d (by omega)
  by_cases h27 : 27 ≤ r ∧ r < 36
  · exact grid_spec' rc27 r (by omega) (by omega) d (by omega)
  by_cases h36 : 36 ≤ r ∧ r < 45
  · exact grid_spec' rc36 r (by omega) (by omega) d (by omega)
  by_cases h45 : 45 ≤ r ∧ r < 54
  · exact grid_spec' rc45 r (by omega) (by omega) d (by omega)
  by_cases h54 : 54 ≤ r ∧ r < 63
  · exact grid_spec' rc54 r (by omega) (by omega) d (by omega)
  by_cases h63 : 63 ≤ r ∧ r < 72
  · exact grid_spec' rc63 r (by omega) (by omega) d (by omega)
  by_cases h72 : 72 ≤ r ∧ r < 81
  · exact grid_spec' rc72 r (by omega) (by omega) d (by omega)
  by_cases h81 : 81 ≤ r ∧ r < 90
  · exact grid_spec' rc81 r (by omega) (by omega) d (by omega)
  by_cases h90 : 90 ≤ r ∧ r < 99
  · exact grid_spec' rc90 r (by omega) (by omega) d (by omega)
  by_cases h99 : 99 ≤ r ∧ r < 108
  · exact grid_spec' rc99 r (by omega) (by omega) d (by omega)
  by_cases h108 : 108 ≤ r ∧ r < 117
  · exact grid_spec' rc108 r (by omega) (by omega) d (by omega)
  by_cases h117 : 117 ≤ r ∧ r < 126
  · exact grid_spec' rc117 r (by omega) (by omega) d (by omega)
  by_cases h126 : 126 ≤ r ∧ r < 135
  · exact grid_spec' rc126 r (by omega) (by omega) d (by omega)
  omega

end FR
end Auto
end SuperpermLowerBounds
