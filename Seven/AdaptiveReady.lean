import Seven.FusePlan
import Seven.BankTests
import Seven.Flexible
import Seven.SiloSound
import Seven.RakeTests
import Seven.CombTests

namespace SuperpermLowerBounds.Seven.Paid
open T5901J T5901 PS J16 J15 Mixed
set_option maxHeartbeats 3200000

abbrev threeGates : WalletSound.Grid := [(0,9,13),(0,15,7),(0,18,19)]
abbrev twoGates : WalletSound.Grid := [(0,9,13),(0,15,7)]

theorem raked_same : raked1 = saved1 := by
  funext l r
  simp only [raked1, saved1, MeritJ16.Rake.search_eq, MeritJ16.Bank.search_eq]

end SuperpermLowerBounds.Seven.Paid
