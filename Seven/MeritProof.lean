import Seven.Merit
import FiveJ.Path
import LowerBounds.J15Final
import LowerBounds.FastCommonSound

namespace SuperpermLowerBounds.Seven.Merit
open Balance PS KS T5901 J15 J16 FastSound
set_option maxHeartbeats 2400000

theorem correct (n : ℕ) : lookup n = base n := by
  by_cases h : n = 2
  · subst n
    exact J15.look2_tab2 8 85 (base 2)
  rw [lookup,ite_eq_right h]
  have e : base n = base 3 := by simp [base,fee,unit,h]
  rw [e]
  exact J15.look2_tab2 8 85 (base 3)

theorem widen {n : ℕ} (h : n < 256) : (UInt32.ofNat n).toNat = n := by
  rw [UInt32.toNat_ofNat',Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]

theorem approve_ok {caps : List (List ℕ)} {np c i t r d b : ℕ} {a : ℤ} {kd : ℕ → ℕ}
    (fix : caps = D16tab) (hn : np < 256) (hc : c < 256) (hi : i < 256)
    (ht : t < 256) (hr : r < 256) (hd : d < 256) (hb : b < 256) (hk : kd i < 256)
    (ha : -2 ^ 62 ≤ a) (hwa : a ≤ 2 ^ 62)
    (h : pass 6 (fee np) (unit np) np kd (ceiling 7 (fee np) (unit np) (capF caps))
      c i t r d a b = true) :
    approve (UInt32.ofNat np) (UInt32.ofNat c) (UInt32.ofNat i) (UInt32.ofNat (kd i))
      (UInt32.ofNat t) (UInt32.ofNat r) (UInt32.ofNat d) (Int64.ofInt a) (UInt32.ofNat b) = true := by
  subst caps
  unfold approve
  split
  · rfl
  rw [widen hn,widen hk,widen hc,widen hi,widen ht,widen hr,widen hd,
    int64_toInt_ofInt ha hwa,widen hb,correct]
  exact h

theorem leave_ok {np i t r d b : ℕ} {a : ℤ}
    (hn : np < 256) (hi : i < 256) (ht : t < 256) (hr : r < 256) (hd : d < 256)
    (hb : b < 256) (ha : -2 ^ 62 ≤ a) (hwa : a ≤ 2 ^ 62)
    (h : close 6 (fee np) (unit np) np i t r d a b = true) :
    leave (UInt32.ofNat np) (UInt32.ofNat i) (UInt32.ofNat t) (UInt32.ofNat r)
      (UInt32.ofNat d) (Int64.ofInt a) (UInt32.ofNat b) = true := by
  unfold leave
  split
  · rfl
  rw [widen hn,widen hi,widen ht,widen hr,widen hd,int64_toInt_ofInt ha hwa,widen hb]
  exact h

abbrev Ranking (qs : List Q) :=
  Ranked 7 (fee qs.length) (unit qs.length) qs.length

theorem update {qs : List Q} {A B X Y : List (List TRow)} {L N : List TRow}
    (h : Ranking qs X) (e : X = A ++ L :: B)
    (g : ∀ i, Y.getD i [] = if i = A.length then N else X.getD i [])
    (w : wtK 7 N = wtK 7 L) (v : valK 7 N = valK 7 L) : Ranking qs Y := by
  have a : ∀ i, atP 7 (fee qs.length) (unit qs.length) Y i =
      atP 7 (fee qs.length) (unit qs.length) X i := by
    intro i
    unfold atP price
    rw [g]
    split
    · rename_i u
      rw [u,e,getD_mid,w,v]
    rfl
  intro i hi
  rw [a,a]
  exact h i hi

end SuperpermLowerBounds.Seven.Merit
