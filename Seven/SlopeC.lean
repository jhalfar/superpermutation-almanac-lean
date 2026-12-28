import Seven.SlopeSplit
import Seven.CyclicHigh

namespace SuperpermLowerBounds.Seven.Paid
open T5901J T5901 PS J16 J15 Mixed
set_option maxHeartbeats 3200000

theorem cyclicHigh_eq (lo hi a : Nat) (gs : List (ℕ × ℕ × ℕ)) :
    cyclicHigh lo hi a gs = ScalarJ16.Slope.jSearch D16tab closedRow
      [(0,lo,hi),(8,0,0)] (Djokovic.rules a) 46 89 1 256 gs true :=
  congrArg (fun f => f D16tab closedRow [(0,lo,hi),(8,0,0)] (Djokovic.rules a) 46 89 1 256 gs true)
    ScalarJ16.Cyclic.search_eq

/-- Window 24-31 from parts closed by any of the searches, as `readySlopeB` for 16-23. -/
theorem readySlopeC (hT : KS.TableT) (hK : K16.TheoremK16) (full : J16.RX) (prev : K16.T2win 16 23)
    (hi : ThreeCov 91 (upperScalar 24 31 13 [(0,9,13),(0,15,7)]) (rideUpper 24 31 13 [(0,9,13),(0,15,7)]) (cyclicHigh 24 31 13 [(0,9,13),(0,15,7)]))
    (lo : ThreeCov 91 (lowerScalar 24 31 13 [(0,9,13),(0,15,7)]) (rideLower 24 31 13 [(0,9,13),(0,15,7)]) (fuseLower 24 31 13 [(0,9,13),(0,15,7)])) :
    K16.T2win 24 31 := by
  rw [cyclicHigh_eq] at hi
  apply splitSlope (c:=12) hT hK full prev (by decide) (by decide)
  · refine ⟨Djokovic.rules 13,256,[(0,9,13),(0,15,7)],true,?_,?_,hi⟩
    · decide +kernel
    exact RingSlope.normalized (q:=((0,24,31),(13,1000))) (p:=((8,0,0),(-1000,1000))) rfl 1 10 15 40 46 89 1
  refine ⟨lowOptions 13,256,[(0,9,13),(0,15,7)],true,?_,lo⟩
  decide +kernel

end SuperpermLowerBounds.Seven.Paid
