import Seven.FareFull

namespace SuperpermLowerBounds.Seven

structure Open8 : Prop where
  k0 : K16.K0
  k1 : K16.K1
  k2 : K16.K2
  k3 : K16.K3
  k4 : K16.K4
  t1 : KS.TableT → K16.TheoremK16 → LimitedRX → K16.T1
  t2a : KS.TableT → K16.TheoremK16 → LimitedRX → K16.T2win 8 15
  t2b : KS.TableT → K16.TheoremK16 → LimitedRX → K16.T2win 16 23

theorem Open8.finish (e : Open8) :
    ∀ w : List (Fin 7), SuperpermutationBounds.Covers w → 5901 ≤ w.length :=
  Open9.finish ⟨e.k0,e.k1,e.k2,e.k3,e.k4,e.t1,e.t2a,e.t2b,Dual.thirdDone⟩

end SuperpermLowerBounds.Seven
