import Seven.Base

/-! A cut history has a one-dimensional state. The signed maximum by
absolute value breaks ties toward the positive side. -/

namespace SuperpermLowerBounds.Seven

@[inline] def dominant (m M : Int) := if 0 ≤ M + m then M else m

@[inline] def combine (z v : Int) := if 0 ≤ z + v then max z v else min z v

@[inline] def need (v a : Int) := if a ≤ v then min a (-v) else max a (-v)

theorem dominant_step (m M v : Int) (h : m ≤ M) :
    dominant (min m v) (max M v) = combine (dominant m M) v := by
  unfold dominant combine
  split <;> split <;> split <;> omega

theorem combine_need (z v a : Int) :
    a ≤ combine z v ↔ need v a ≤ z := by
  unfold combine need
  split <;> split <;> omega

theorem combine_mono {y z : Int} (h : y ≤ z) (v : Int) :
    combine y v ≤ combine z v := by
  exact (combine_need ..).2 (Int.le_trans ((combine_need y v _).1 (Int.le_refl _)) h)

theorem dominant_cut (m M a : Int) (hm : m ≤ 0) (hM : 0 ≤ M) :
    (0 ≤ m ∨ 0 ≤ M + m ∨ a ≤ m) ↔ min 0 a ≤ dominant m M := by
  unfold dominant
  split <;> omega

end SuperpermLowerBounds.Seven
