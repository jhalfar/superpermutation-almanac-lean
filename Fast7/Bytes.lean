/- Byte tables read and written with machine-word indices, and the relation
   of these operations and of 32-bit word arithmetic to natural numbers.
   A read outside the table gives 0; a write outside the table changes nothing. -/
namespace SuperpermLowerBounds.Seven.Ports.Bytes

theorem lt_usize {T : ByteArray} {i : USize} (h : i < T.usize) : i.toNat < T.size := by
  have h1 := USize.lt_iff_toNat_lt.mp h
  have h2 : T.usize.toNat ≤ T.size := by
    simp only [ByteArray.usize, Nat.toUSize, USize.toNat_ofNat']
    exact Nat.mod_le _ _
  omega

/-! ### Reading the tables and the marks -/

@[inline] def rd8 (T : @& ByteArray) (i : UInt32) : UInt32 :=
  if h : i.toUSize < T.usize then (T.uget i.toUSize (lt_usize h)).toUInt32 else 0

@[inline] def rd16 (T : @& ByteArray) (i : UInt32) : UInt32 := rd8 T i ||| (rd8 T (i+1) <<< 8)

@[inline] def rd32 (T : @& ByteArray) (i : UInt32) : UInt32 := rd16 T i ||| (rd16 T (i+2) <<< 16)

@[inline] def mget (B : @& ByteArray) (c : UInt32) : UInt8 :=
  if h : c.toUSize < B.usize then B.uget c.toUSize (lt_usize h) else 0

@[inline] def mset (B : ByteArray) (c : UInt32) (v : UInt8) : ByteArray :=
  if h : c.toUSize < B.usize then B.uset c.toUSize v (lt_usize h) else B

/-! ### The same operations with natural-number indices -/

theorem usize_lt {B : ByteArray} {c : UInt32} (hB : B.size < 4294967296) :
    c.toUSize < B.usize ↔ c.toNat < B.size := by
  rw [USize.lt_iff_toNat_lt]
  have h2 : B.usize.toNat = B.size := by
    simp only [ByteArray.usize, Nat.toUSize, USize.toNat_ofNat']
    apply Nat.mod_eq_of_lt
    have h3 : 4294967296 ≤ 2 ^ System.Platform.numBits := USize.le_size
    omega
  rw [h2]
  simp

theorem mget_eq {B : ByteArray} (hB : B.size < 4294967296) (c : UInt32) :
    mget B c = B.get! c.toNat := by
  unfold mget
  split
  · rename_i h
    have h' := (usize_lt hB).mp h
    simp [ByteArray.uget, ByteArray.get!, h']
  · rename_i h
    have h' : ¬ c.toNat < B.size := fun k => h ((usize_lt hB).mpr k)
    have h2 : ¬ c.toNat < B.data.size := h'
    show (0:UInt8) = B.data[c.toNat]!
    exact (getElem!_neg B.data c.toNat h2).symm

theorem mset_eq {B : ByteArray} (hB : B.size < 4294967296) (c : UInt32) (v : UInt8) :
    mset B c v = B.set! c.toNat v := by
  unfold mset
  split
  · rename_i h
    have h' : c.toNat < B.size := (usize_lt hB).mp h
    simp [ByteArray.uset, ByteArray.set!, Array.setIfInBounds, h']
  · rename_i h
    have h' : ¬ c.toNat < B.size := fun k => h ((usize_lt hB).mpr k)
    simp [ByteArray.set!, Array.setIfInBounds, h']

theorem size_set! (B : ByteArray) (c : Nat) (v : UInt8) : (B.set! c v).size = B.size := by
  show (B.data.setIfInBounds c v).size = B.data.size
  exact Array.size_setIfInBounds ..

theorem get!_set! (B : ByteArray) (c i : Nat) (v : UInt8) :
    (B.set! c v).get! i = if c = i ∧ c < B.size then v else B.get! i := by
  simp only [ByteArray.get!, ByteArray.set!, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
  by_cases h : c = i
  · subst h
    by_cases h2 : c < B.size
    · simp [h2]
    · simp [h2]
  · simp [h]

/-! ### Machine words against natural numbers -/

theorem beq32 (a b : UInt32) : (a == b) = (a.toNat == b.toNat) := by
  rw [Bool.eq_iff_iff]; simp [UInt32.toNat_inj]
theorem mod2_32 (m : UInt32) : (m % 2 == 1) = (m.toNat % 2 == 1) := by
  rw [beq32]; simp [UInt32.toNat_mod]

theorem zero32 (m : UInt32) : (m == 0) = (m.toNat == 0) := by
  rw [beq32]; rfl

theorem half32 (m : UInt32) : (m / 2).toNat = m.toNat / 2 := by
  simp [UInt32.toNat_div]
theorem testBit5 (m : Nat) : m.testBit 5 = (m / 32 % 2 == 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ 5) with h | h <;> simp [h]

theorem bit5_32 (m : UInt32) : (m / 32 % 2 == 1) = m.toNat.testBit 5 := by
  rw [testBit5, beq32]; simp [UInt32.toNat_mod, UInt32.toNat_div]

theorem mod32 (m : UInt32) : (m % 32).toNat = m.toNat % 32 := by
  simp [UInt32.toNat_mod]
theorem bne32 (a b : UInt32) : (a != b) = (a.toNat != b.toNat) := by
  simp [bne, beq32]

theorem le32 (a b : UInt32) : decide (a ≤ b) = decide (a.toNat ≤ b.toNat) := by
  simp [UInt32.le_iff_toNat_le]

theorem le4 (a : UInt32) : decide (a ≤ 4) = decide (a.toNat ≤ 4) := le32 a 4

theorem le4p (a : UInt32) : (a ≤ 4) ↔ (a.toNat ≤ 4) := UInt32.le_iff_toNat_le

theorem nz32 (a : UInt32) : (a != 0) = (a.toNat != 0) := bne32 a 0

theorem and23 (a : UInt32) : (a &&& 23).toNat = a.toNat &&& 23 := by
  simp [UInt32.toNat_and]

theorem ofNat_toNat32 (q : UInt32) : q.toNat.toUInt32 = q := by
  apply UInt32.toNat_inj.mp
  simp [Nat.toUInt32]

end SuperpermLowerBounds.Seven.Ports.Bytes
