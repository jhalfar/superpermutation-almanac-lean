import Cert.WSpec
import Cert.RSpec
import Cert.Cap0
import Search.F0.Rec

set_option maxHeartbeats 0

namespace SuperpermLowerBounds
namespace Auto
namespace F0

open Cert

theorem rc0_0 : allIdx (fun r => allIdx (fun d => pR capT 0 0 84 20 31 5 rl 1 134 85 0 r d) 0 85) 0 8 = true := by decide +kernel

theorem rc0_8 : allIdx (fun r => allIdx (fun d => pR capT 0 0 84 20 31 5 rl 1 134 85 0 r d) 0 85) 8 8 = true := by decide +kernel

theorem rc0_16 : allIdx (fun r => allIdx (fun d => pR capT 0 0 84 20 31 5 rl 1 134 85 0 r d) 0 85) 16 8 = true := by decide +kernel

theorem rc0_24 : allIdx (fun r => allIdx (fun d => pR capT 0 0 84 20 31 5 rl 1 134 85 0 r d) 0 85) 24 8 = true := by decide +kernel

theorem rc0_32 : allIdx (fun r => allIdx (fun d => pR capT 0 0 84 20 31 5 rl 1 134 85 0 r d) 0 85) 32 8 = true := by decide +kernel

theorem rc0_40 : allIdx (fun r => allIdx (fun d => pR capT 0 0 84 20 31 5 rl 1 134 85 0 r d) 0 85) 40 8 = true := by decide +kernel

theorem rc0_48 : allIdx (fun r => allIdx (fun d => pR capT 0 0 84 20 31 5 rl 1 134 85 0 r d) 0 85) 48 8 = true := by decide +kernel

theorem rc0_56 : allIdx (fun r => allIdx (fun d => pR capT 0 0 84 20 31 5 rl 1 134 85 0 r d) 0 85) 56 8 = true := by decide +kernel

theorem rc0_64 : allIdx (fun r => allIdx (fun d => pR capT 0 0 84 20 31 5 rl 1 134 85 0 r d) 0 85) 64 8 = true := by decide +kernel

theorem rc0_72 : allIdx (fun r => allIdx (fun d => pR capT 0 0 84 20 31 5 rl 1 134 85 0 r d) 0 85) 72 8 = true := by decide +kernel

theorem rc0_80 : allIdx (fun r => allIdx (fun d => pR capT 0 0 84 20 31 5 rl 1 134 85 0 r d) 0 85) 80 8 = true := by decide +kernel

theorem rc0_88 : allIdx (fun r => allIdx (fun d => pR capT 0 0 84 20 31 5 rl 1 134 85 0 r d) 0 85) 88 8 = true := by decide +kernel

theorem rc0_96 : allIdx (fun r => allIdx (fun d => pR capT 0 0 84 20 31 5 rl 1 134 85 0 r d) 0 85) 96 8 = true := by decide +kernel

theorem rc0_104 : allIdx (fun r => allIdx (fun d => pR capT 0 0 84 20 31 5 rl 1 134 85 0 r d) 0 85) 104 8 = true := by decide +kernel

theorem rc0_112 : allIdx (fun r => allIdx (fun d => pR capT 0 0 84 20 31 5 rl 1 134 85 0 r d) 0 85) 112 8 = true := by decide +kernel

theorem rc0_120 : allIdx (fun r => allIdx (fun d => pR capT 0 0 84 20 31 5 rl 1 134 85 0 r d) 0 85) 120 8 = true := by decide +kernel

theorem rc0_128 : allIdx (fun r => allIdx (fun d => pR capT 0 0 84 20 31 5 rl 1 134 85 0 r d) 0 85) 128 7 = true := by decide +kernel

theorem hp : ∀ t r d, t < 1 → r ≤ 134 → d < 85 → pR capT 0 0 84 20 31 5 rl 1 134 85 t r d = true := by
  intro t r d ht hr hd
  interval_cases t
  · skip
    by_cases h0 : 0 ≤ r ∧ r < 8
    · exact grid_spec' rc0_0 r (by omega) (by omega) d hd
    by_cases h8 : 8 ≤ r ∧ r < 16
    · exact grid_spec' rc0_8 r (by omega) (by omega) d hd
    by_cases h16 : 16 ≤ r ∧ r < 24
    · exact grid_spec' rc0_16 r (by omega) (by omega) d hd
    by_cases h24 : 24 ≤ r ∧ r < 32
    · exact grid_spec' rc0_24 r (by omega) (by omega) d hd
    by_cases h32 : 32 ≤ r ∧ r < 40
    · exact grid_spec' rc0_32 r (by omega) (by omega) d hd
    by_cases h40 : 40 ≤ r ∧ r < 48
    · exact grid_spec' rc0_40 r (by omega) (by omega) d hd
    by_cases h48 : 48 ≤ r ∧ r < 56
    · exact grid_spec' rc0_48 r (by omega) (by omega) d hd
    by_cases h56 : 56 ≤ r ∧ r < 64
    · exact grid_spec' rc0_56 r (by omega) (by omega) d hd
    by_cases h64 : 64 ≤ r ∧ r < 72
    · exact grid_spec' rc0_64 r (by omega) (by omega) d hd
    by_cases h72 : 72 ≤ r ∧ r < 80
    · exact grid_spec' rc0_72 r (by omega) (by omega) d hd
    by_cases h80 : 80 ≤ r ∧ r < 88
    · exact grid_spec' rc0_80 r (by omega) (by omega) d hd
    by_cases h88 : 88 ≤ r ∧ r < 96
    · exact grid_spec' rc0_88 r (by omega) (by omega) d hd
    by_cases h96 : 96 ≤ r ∧ r < 104
    · exact grid_spec' rc0_96 r (by omega) (by omega) d hd
    by_cases h104 : 104 ≤ r ∧ r < 112
    · exact grid_spec' rc0_104 r (by omega) (by omega) d hd
    by_cases h112 : 112 ≤ r ∧ r < 120
    · exact grid_spec' rc0_112 r (by omega) (by omega) d hd
    by_cases h120 : 120 ≤ r ∧ r < 128
    · exact grid_spec' rc0_120 r (by omega) (by omega) d hd
    by_cases h128 : 128 ≤ r ∧ r < 135
    · exact grid_spec' rc0_128 r (by omega) (by omega) d hd
    omega

end F0
end Auto
end SuperpermLowerBounds
