import LowerBounds.FastK16Search
/- Same little-endian bytes as Stefan Djokovic's FastK16.baGetI64.
Use a single bounds test for a full word and the original read for a short tail. -/
namespace SuperpermLowerBounds.Seven.Read
open FastK16
theorem offset {n i k : USize} (p : i ≤ n) (q : 8 ≤ n-i) (u : k < 8) : i+k < n := by
  rw [USize.lt_iff_toNat_lt,USize.toNat_add]
  have z : i.toNat + k.toNat < n.toNat := by
    rw [USize.le_iff_toNat_le] at q
    rw [USize.toNat_sub_of_le _ _ p] at q
    have e := USize.lt_iff_toNat_lt.mp u
    omega
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) z

@[inline] def octet (b : ByteArray) (i : USize) (p : i ≤ b.usize) (q : 8 ≤ b.usize-i) (k : USize) (u : k < 8) : UInt8 :=
  b.uget (i+k) (lt_ba_size_of_lt_usize (offset p q u))

theorem byte_eq (b : ByteArray) (i : USize) (p : i ≤ b.usize) (q : 8 ≤ b.usize-i) (k : USize) (u : k < 8) :
    octet b i p q k u = baGetU8 b (i+k) := by
  rw [baGetU8, dite_eq_left (offset p q u)]
  rfl

@[noinline] def fallback (b : ByteArray) (i : USize) := baGetI64 b i

@[inline] def word (b : ByteArray) (idx : USize) : Int64 :=
  let o := idx * 8
  if p : o ≤ b.usize then
    if q : 8 ≤ b.usize-o then
      let b0 := (octet b o p q 0 (by simp [USize.lt_iff_toNat_lt])).toUInt64
      let b1 := (octet b o p q 1 (by simp [USize.lt_iff_toNat_lt])).toUInt64
      let b2 := (octet b o p q 2 (by simp [USize.lt_iff_toNat_lt])).toUInt64
      let b3 := (octet b o p q 3 (by simp [USize.lt_iff_toNat_lt])).toUInt64
      let b4 := (octet b o p q 4 (by simp [USize.lt_iff_toNat_lt])).toUInt64
      let b5 := (octet b o p q 5 (by simp [USize.lt_iff_toNat_lt])).toUInt64
      let b6 := (octet b o p q 6 (by simp [USize.lt_iff_toNat_lt])).toUInt64
      let b7 := (octet b o p q 7 (by simp [USize.lt_iff_toNat_lt])).toUInt64
      (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24) |||
       (b4 <<< 32) ||| (b5 <<< 40) ||| (b6 <<< 48) ||| (b7 <<< 56)).toInt64
    else fallback b idx
  else fallback b idx

theorem word_eq (b : ByteArray) (i : USize) : word b i = baGetI64 b i := by
  unfold word
  dsimp only
  split
  · split
    · simp only [byte_eq, USize.add_zero,baGetI64]
    · rfl
  · rfl

end SuperpermLowerBounds.Seven.Read
