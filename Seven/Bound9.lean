import Seven.Bound10
import Seven.JoinBands5
import PriorSeed

namespace SuperpermLowerBounds.Seven
open Diagram

structure Open9 : Prop where
  k0 : K16.K0
  k1 : K16.K1
  k2 : K16.K2
  k3 : K16.K3
  k4 : K16.K4
  t1 : KS.TableT → K16.TheoremK16 → LimitedRX → K16.T1
  t2a : KS.TableT → K16.TheoremK16 → LimitedRX → K16.T2win 8 15
  t2b : KS.TableT → K16.TheoremK16 → LimitedRX → K16.T2win 16 23
  t3 : KS.TableT → K16.TheoremK16 → LimitedRX → Paid.Third

/-- Row 5 follows from the seeds and the rows 0..4 that `Open9` already supplies. -/
theorem Open9.fifth (e : Open9) : K16.K5 :=
  k5Verified
    (Ports.Prior.seeded
      (getSeeds doneInitial0p0t71 doneInitial1p0t71 doneInitial2p0t71
        doneInitial3p0t71 doneInitial4p0t71)
      e.k0 e.k1 e.k2 e.k3 e.k4)

theorem Open9.finish (e : Open9) :
    ∀ w : List (Fin 7), SuperpermutationBounds.Covers w → 5901 ≤ w.length :=
  Open10.finish ⟨e.k0,e.k1,e.k2,e.k3,e.k4,e.fifth,e.t1,e.t2a,e.t2b,e.t3⟩

end SuperpermLowerBounds.Seven
