import Seven.LowC
import Seven.SlopeC
import Seven.HighC
import Seven.FifthCheck
import Seven.FourthCheck
import Seven.Claims
import Seven.PassedH
import Seven.PassedF
import Seven.PassedD
import Seven.PassedI
import Seven.PassedG
import Seven.FullTable
import Seven.LowerTail
import Seven.UpperTail
import Seven.PassedE
namespace SuperpermLowerBounds.Seven

structure Open10 : Prop where
  k0 : K16.K0
  k1 : K16.K1
  k2 : K16.K2
  k3 : K16.K3
  k4 : K16.K4
  k5 : K16.K5
  t1 : KS.TableT → K16.TheoremK16 → LimitedRX → K16.T1
  t2a : KS.TableT → K16.TheoremK16 → LimitedRX → K16.T2win 8 15
  t2b : KS.TableT → K16.TheoremK16 → LimitedRX → K16.T2win 16 23
  t3 : KS.TableT → K16.TheoremK16 → LimitedRX → Paid.Third

theorem Open10.joint (e : Open10) (t : KS.TableT) (k : K16.TheoremK16) (rx : LimitedRX) :
    JointChecks :=
  let t1 := e.t1 t k rx
  let t2a := e.t2a t k rx
  let t2b := e.t2b t k rx
  let t2c := Paid.readySlopeC t k (fullTable t) t2b Paid.upperC Paid.lowerC
  let t2d := passD k rx
  let t2e := passE t k t2c
  let t2f := passF k rx
  let t2g := passG t k (Rim.unite t2d t2e)
  let t2h := passH k rx
  let t2i := passI t k rx
  let t2j := Paid.longWindow t k (fullTable t) (Rim.unite t2h t2i)
    Paid.coveredJ1Upper Paid.coveredJ1Lower Paid.coveredJ2Upper Paid.coveredJ2Lower Paid.coveredJ3Upper Paid.coveredJ3Lower
  let t3 := e.t3 t k rx
  let t4 := Paid.issue_t4 t k rx (fullTable t) (Paid.ready4 Paid.coveredJsFourth)
  let t5 := Paid.readyT5 k Paid.coveredProfit5
  ⟨t1, t2a, t2b, t2c, t2d, t2e, t2f, t2g, t2h, t2i, t2j, t3, t4, t5⟩

theorem Open10.finish (e : Open10) :
    ∀ w : List (Fin 7), SuperpermutationBounds.Covers w → 5901 ≤ w.length :=
  conclusion ⟨e.k0,e.k1,e.k2,e.k3,e.k4,e.k5,e.joint⟩

end SuperpermLowerBounds.Seven
