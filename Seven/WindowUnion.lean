import Seven.Dual

namespace SuperpermLowerBounds.Seven.Paid
open T5901J T5901 PS J16 J15 Mixed
set_option maxHeartbeats 3200000

theorem contiguous {l u w : ℕ} (a : K16.T2win l u) (b : K16.T2win (u+1) w) :
    K16.T2win l w := by
  intro Ls hp hS hW
  cases hp
  rename_i A As hA hAs
  cases hAs
  rename_i B Bs hB hBs
  cases hBs
  obtain ⟨hr,lo,hi⟩ := hA
  rcases le_or_gt (PS.holesT 7 A) u with e|e
  · exact a [A,B] (.cons ⟨hr,lo,e⟩ (.cons hB .nil)) hS hW
  exact b [A,B] (.cons ⟨hr,e,hi⟩ (.cons hB .nil)) hS hW

theorem ready1 (hT : KS.TableT) (hK : K16.TheoremK16) (full : J16.RX) (prev : K16.T2win 48 55)
    (hi : Cov 91 (upperTest 56 63 25 [(0,9,13),(0,15,7)]))
    (lo : Cov 91 (lowerTest 56 63 25 [(0,9,13),(0,15,7)])) :
    K16.T2win 56 63 := by
  apply splitAfter (c:=24) hT hK full prev (by decide) (by decide)
  · refine ⟨Djokovic.rules 25,256,[(0,9,13),(0,15,7)],true,?_,hi⟩
    decide +kernel
  refine ⟨lowOptions 25,256,[(0,9,13),(0,15,7)],true,?_,lo⟩
  decide +kernel

theorem ready2 (hT : KS.TableT) (hK : K16.TheoremK16) (full : J16.RX) (prev : K16.T2win 56 63)
    (hi : Cov 91 (upperTest 64 69 28 [(0,9,13),(0,15,7)]))
    (lo : Cov 91 (lowerTest 64 69 28 [(0,9,13),(0,15,7)])) :
    K16.T2win 64 69 := by
  apply splitAfter (c:=27) hT hK full prev (by decide) (by decide)
  · refine ⟨Djokovic.rules 28,256,[(0,9,13),(0,15,7)],true,?_,hi⟩
    decide +kernel
  refine ⟨lowOptions 28,256,[(0,9,13),(0,15,7)],true,?_,lo⟩
  decide +kernel

theorem ready3 (hT : KS.TableT) (hK : K16.TheoremK16) (full : J16.RX) (prev : K16.T2win 64 69)
    (hi : Cov 91 (upperTest 70 89 31 [(0,9,13),(0,15,7)]))
    (lo : Cov 91 (lowerTest 70 89 31 [(0,9,13),(0,15,7)])) :
    K16.T2win 70 89 := by
  apply splitAfter (c:=30) hT hK full prev (by decide) (by decide)
  · refine ⟨Djokovic.rules 31,256,[(0,9,13),(0,15,7)],true,?_,hi⟩
    decide +kernel
  refine ⟨lowOptions 31,256,[(0,9,13),(0,15,7)],true,?_,lo⟩
  decide +kernel

theorem longWindow (hT : KS.TableT) (hK : K16.TheoremK16) (full : J16.RX) (prev : K16.T2win 48 55)
    (hi1 : Cov 91 (upperTest 56 63 25 [(0,9,13),(0,15,7)]))
    (lo1 : Cov 91 (lowerTest 56 63 25 [(0,9,13),(0,15,7)]))
    (hi2 : Cov 91 (upperTest 64 69 28 [(0,9,13),(0,15,7)]))
    (lo2 : Cov 91 (lowerTest 64 69 28 [(0,9,13),(0,15,7)]))
    (hi3 : Cov 91 (upperTest 70 89 31 [(0,9,13),(0,15,7)]))
    (lo3 : Cov 91 (lowerTest 70 89 31 [(0,9,13),(0,15,7)])) :
    K16.T2win 56 89 := by
  have a := ready1 hT hK full prev hi1 lo1
  have b := ready2 hT hK full a hi2 lo2
  have d := ready3 hT hK full b hi3 lo3
  exact contiguous (contiguous a b) d

theorem ready4 (h : Cov 91 (fourth [(0,9,13),(0,15,7)])) :
    RimEv closedRow [(0,8,77),(5,0,0),(5,0,0)] r4 56 77 2 := by
  refine ⟨fourthRules,256,[(0,9,13),(0,15,7)],true,?_,h⟩
  decide +kernel

end SuperpermLowerBounds.Seven.Paid
