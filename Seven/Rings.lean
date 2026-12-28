import LowerBounds.ScalarJ16Sound
import Seven.Paid

namespace SuperpermLowerBounds.Seven.Paid
open T5901J T5901 PS J16 J15 Mixed
set_option maxHeartbeats 3200000

theorem orderedShare {A B C : List TRow} (h : KS.SharedLe [A,B,C] 2)
    {Y : List (List TRow)} (p : Y.Perm [A,B,C]) : KS.SharedLe Y 2 := by
  obtain ⟨k,d,st,e,u⟩ := h
  exact ⟨k,d,(p.flatMap_right KS.blocksT).trans st,e,u⟩

end SuperpermLowerBounds.Seven.Paid
