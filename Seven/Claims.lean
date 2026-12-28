import Seven.Initial
import Seven.Ancestors
import LowerBounds.F5901
import Seven.JoinBands
import Seven.JoinMiddle
import Seven.Result7
import LowerBounds.PProfNative
import Seven.Bands0t127
import Seven.Initial0p0t71
import Seven.Initial1p0t71
import Seven.Initial2p0t71
import Seven.Initial3p0t71
import Seven.Initial4p0t71

namespace SuperpermLowerBounds.Seven
open T5899 T5900 T5901 T5901J J16 Diagram

structure JointChecks : Prop where
  t1 : K16.T1
  t2a : K16.T2win 8 15
  t2b : K16.T2win 16 23
  t2c : K16.T2win 24 31
  t2d : K16.T2up 32 39 17
  t2e : K16.T2lo 32 39 17
  t2f : K16.T2up 40 47 20
  t2g : K16.T2lo 40 47 20
  t2h : K16.T2up 48 55 23
  t2i : K16.T2lo 48 55 23
  t2j : K16.T2win 56 89
  t3 : Paid.Third
  t4 : Paid.Fourth
  t5 : K16.T5

structure Requests : Prop where
  k0 : K16.K0
  k1 : K16.K1
  k2 : K16.K2
  k3 : K16.K3
  k4 : K16.K4
  k5 : K16.K5
  joint : KS.TableT → K16.TheoremK16 → LimitedRX → JointChecks

theorem fromChecks (seed : Seeds) (r : commonRing 0 127 = false) (f : FFchecks)
    (e : Requests) :
    ∀ w : List (Fin 7), SuperpermutationBounds.Covers w → 5901 ≤ w.length := by
  have k := rising seed
    ⟨e.k0,e.k1,e.k2,e.k3,e.k4,e.k5,
      k6Verified (Ports.Prior.seeded seed e.k0 e.k1 e.k2 e.k3 e.k4) e.k5,
      verified7W96,verified8W96,verified9W96,verified10W96⟩
  have b := band_ok k r
  have hRX := band_short b
  have hT := oldTable k b
  have hC := oldCaps k b
  have hF := oldProfiles k f
  have j := e.joint hT k hRX
  have t2 : K16.T2 :=
    ⟨j.t2a, j.t2b, j.t2c,
     j.t2d, j.t2e, j.t2f,
     j.t2g, j.t2h, j.t2i, j.t2j⟩
  exact covers_5901_of_statements hC hF hT k
    ⟨j.t1, t2, j.t3, j.t4, j.t5,
     fourClasses hT k hRX⟩

theorem conclusion (e : Requests) :
    ∀ w : List (Fin 7), SuperpermutationBounds.Covers w → 5901 ≤ w.length :=
  fromChecks
    (getSeeds doneInitial0p0t71 doneInitial1p0t71 doneInitial2p0t71
      doneInitial3p0t71 doneInitial4p0t71)
    doneBands0t127
    ⟨PS.prof36,PS.prof26,PS.prof34,PS.prof14,PS.prof4⟩ e

end SuperpermLowerBounds.Seven
