import LowerBounds.SSearch
import LB11.Engine

/-!
# The arithmetic of the engine is the arithmetic of `SSearch.lean`

For codes below `2 ^ 44` (11 hexadecimal digits) the `UInt64` operations of `Engine.lean` give the numbers of
`exc 11`, `doorc 11`, `canon 11` and of the six entries of `children`.
-/

namespace SuperpermLowerBounds
namespace E11

open S

set_option maxRecDepth 100000

theorem ut1 : (1 : UInt64).toNat = 1 := rfl

theorem ut4 : (4 : UInt64).toNat = 4 := rfl

theorem lt64 {x : Nat} (h : x < 17592186044416) : x < 18446744073709551616 :=
  Nat.lt_trans h (by decide)

theorem exc11 (c : Nat) : exc 11 c = c % 16 * 1099511627776 + c / 16 := rfl

theorem doorc11 (x : Nat) : doorc 11 x =
    x % 68719476736 * 256 + x / 68719476736 % 16 * 16 + x / 1099511627776 := rfl

theorem excE_toNat (D : UInt64) (h : D.toNat < 17592186044416) :
    (excE D).toNat = exc 11 D.toNat ∧ (excE D).toNat < 17592186044416 := by
  have b1 : D.toNat % 16 * 1099511627776 + D.toNat / 16 < 17592186044416 := by omega
  have b0 : D.toNat % 16 * 1099511627776 < 18446744073709551616 :=
    lt64 (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) b1)
  rw [exc11]
  unfold excE
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, UInt64.reduceToNat]
  rw [Nat.mod_eq_of_lt b0, Nat.mod_eq_of_lt (lt64 b1)]
  exact ⟨rfl, b1⟩

theorem doorcE_toNat (x : UInt64) (h : x.toNat < 17592186044416) :
    (doorcE x).toNat = doorc 11 x.toNat ∧ (doorcE x).toNat < 17592186044416 := by
  have b3 : x.toNat % 68719476736 * 256 + x.toNat / 68719476736 % 16 * 16 + x.toNat / 1099511627776
      < 17592186044416 := by omega
  have b2 : x.toNat % 68719476736 * 256 + x.toNat / 68719476736 % 16 * 16 < 17592186044416 := by omega
  have b1 : x.toNat / 68719476736 % 16 * 16 < 17592186044416 := by omega
  have b0 : x.toNat % 68719476736 * 256 < 17592186044416 := by omega
  rw [doorc11]
  unfold doorcE
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, UInt64.reduceToNat]
  rw [Nat.mod_eq_of_lt (lt64 b0), Nat.mod_eq_of_lt (lt64 b1), Nat.mod_eq_of_lt (lt64 b2),
    Nat.mod_eq_of_lt (lt64 b3)]
  exact ⟨rfl, b3⟩

/-! ### `Nat.log2` by halving the range -/

theorem log2_split {t : Nat} (w : Nat) (h : 2 ^ w ≤ t) : Nat.log2 t = w + Nat.log2 (t / 2 ^ w) := by
  have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
  have hq : t / 2 ^ w ≠ 0 := by
    have := (Nat.le_div_iff_mul_le hpos).mpr (by rw [Nat.one_mul]; exact h)
    omega
  have ht : t ≠ 0 := by omega
  rw [Nat.log2_eq_iff ht]
  have h1 := Nat.log2_self_le hq
  have h2 := @Nat.lt_log2_self (t / 2 ^ w)
  generalize Nat.log2 (t / 2 ^ w) = L at h1 h2
  constructor
  · rw [Nat.pow_add]
    have := (Nat.le_div_iff_mul_le hpos).mp h1
    rw [Nat.mul_comm]
    exact this
  · rw [show w + L + 1 = w + (L + 1) by omega, Nat.pow_add]
    have := (Nat.div_lt_iff_lt_mul hpos).mp h2
    rw [Nat.mul_comm]
    exact this

theorem lg_step (w : Nat) (cw cp : UInt64) (hcw : cw.toNat = w) (hcp : cp.toNat = 2 ^ w) (hw : w ≤ 32)
    (g : UInt64 → UInt64) (hg : ∀ t : UInt64, t.toNat < 2 ^ w → (g t).toNat = Nat.log2 t.toNat)
    (t : UInt64) (ht : t.toNat < 2 ^ w * 2 ^ w) :
    (if cp ≤ t then cw + g (t / cp) else g t).toNat = Nat.log2 t.toNat := by
  have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
  by_cases h : cp ≤ t
  · rw [if_pos h]
    have h' : 2 ^ w ≤ t.toNat := by rw [← hcp]; exact UInt64.le_iff_toNat_le.mp h
    have hq : (t / cp).toNat < 2 ^ w := by
      rw [UInt64.toNat_div, hcp]
      exact (Nat.div_lt_iff_lt_mul hpos).mpr ht
    rw [UInt64.toNat_add, hcw, hg _ hq, UInt64.toNat_div, hcp, ← log2_split w h']
    apply Nat.mod_eq_of_lt
    have := Nat.log2_le_self t.toNat
    have hl : Nat.log2 t.toNat < 64 := by
      rw [Nat.log2_lt (by omega)]
      exact UInt64.toNat_lt t
    have : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    omega
  · rw [if_neg h]
    have h' : t.toNat < 2 ^ w := by
      rw [← hcp]
      exact Nat.lt_of_not_le (fun h2 => h (UInt64.le_iff_toNat_le.mpr h2))
    exact hg t h'

theorem lg1_toNat (t : UInt64) (ht : t.toNat < 2 ^ 2) : (lg1 t).toNat = Nat.log2 t.toNat := by
  unfold lg1
  have e : (2 : Nat) ^ 2 = 4 := rfl
  rw [e] at ht
  by_cases h : (2 : UInt64) ≤ t
  · rw [if_pos h]
    have h' : 2 ≤ t.toNat := UInt64.le_iff_toNat_le.mp h
    have : t.toNat = 2 ∨ t.toNat = 3 := by omega
    rcases this with h3 | h3 <;> rw [h3] <;> rfl
  · rw [if_neg h]
    have h' : t.toNat < 2 := Nat.lt_of_not_le (fun h2 => h (UInt64.le_iff_toNat_le.mpr h2))
    have : t.toNat = 0 ∨ t.toNat = 1 := by omega
    rcases this with h3 | h3 <;> rw [h3] <;> rfl

theorem lg2_toNat (t : UInt64) (ht : t.toNat < 2 ^ 4) : (lg2 t).toNat = Nat.log2 t.toNat :=
  lg_step 2 2 4 rfl rfl (by decide) lg1 lg1_toNat t ht

theorem lg4_toNat (t : UInt64) (ht : t.toNat < 2 ^ 8) : (lg4 t).toNat = Nat.log2 t.toNat :=
  lg_step 4 4 16 rfl rfl (by decide) lg2 lg2_toNat t ht

theorem lg8_toNat (t : UInt64) (ht : t.toNat < 2 ^ 16) : (lg8 t).toNat = Nat.log2 t.toNat :=
  lg_step 8 8 256 rfl rfl (by decide) lg4 lg4_toNat t ht

theorem lg16_toNat (t : UInt64) (ht : t.toNat < 2 ^ 32) : (lg16 t).toNat = Nat.log2 t.toNat :=
  lg_step 16 16 65536 rfl rfl (by decide) lg8 lg8_toNat t ht

theorem lg32_toNat (t : UInt64) : (lg32 t).toNat = Nat.log2 t.toNat :=
  lg_step 32 32 4294967296 rfl rfl (by decide) lg16 lg16_toNat t (UInt64.toNat_lt t)

/-! ### The position of the digit 11 and the class name -/

theorem pos11 (c : Nat) : pos 11 c =
    Nat.log2 (((((c ^^^ 0xBBBBBBBBBBBBBBBB) &&& 0x7777777777777777) + 0x7777777777777777 |||
      (c ^^^ 0xBBBBBBBBBBBBBBBB)) &&& 0x8888888888888888) ^^^ 0x8888888888888888) / 4 := rfl

theorem posE_toNat (c : UInt64) : (posE c).toNat = pos 11 c.toNat := by
  rw [pos11]
  unfold posE
  have hb : (c.toNat ^^^ 0xBBBBBBBBBBBBBBBB) &&& 0x7777777777777777 ≤ 0x7777777777777777 :=
    Nat.and_le_right
  have hs : ((c.toNat ^^^ 0xBBBBBBBBBBBBBBBB) &&& 0x7777777777777777) + 0x7777777777777777
      < 18446744073709551616 := by omega
  simp only [UInt64.toNat_div, lg32_toNat, UInt64.toNat_xor, UInt64.toNat_and, UInt64.toNat_or,
    UInt64.toNat_add, UInt64.reduceToNat]
  rw [Nat.mod_eq_of_lt hs]

theorem pw_eq (n : Nat) : pw n = 2 ^ (4 * n) := by
  show Nat.pow 16 n = 2 ^ (4 * n)
  rw [Nat.pow_mul]
  rfl

theorem rotl11 (c i : Nat) : rotl 11 c i = c % pw (11 - i) * pw i + c / pw (11 - i) := rfl

/-- A rotation of a code below `2 ^ 44` stays below `2 ^ 44`. -/
theorem rot_lt {c m e : Nat} (h : c < 2 ^ (4 * m) * 2 ^ (4 * e)) :
    c % 2 ^ (4 * m) * 2 ^ (4 * e) + c / 2 ^ (4 * m) < 2 ^ (4 * m) * 2 ^ (4 * e) := by
  have hm : 0 < 2 ^ (4 * m) := Nat.two_pow_pos _
  have h1 : c % 2 ^ (4 * m) + 1 ≤ 2 ^ (4 * m) := Nat.mod_lt _ hm
  have h2 : c / 2 ^ (4 * m) < 2 ^ (4 * e) := by
    rw [Nat.div_lt_iff_lt_mul hm, Nat.mul_comm]
    exact h
  have h3 := Nat.mul_le_mul_right (2 ^ (4 * e)) h1
  rw [Nat.succ_mul] at h3
  omega

theorem shl1_toNat (s : UInt64) (h : s.toNat < 64) : ((1 : UInt64) <<< s).toNat = 2 ^ s.toNat := by
  rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt h, ut1, Nat.one_shiftLeft]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)

theorem rotlE_toNat (c i : UInt64) (hc : c.toNat < 17592186044416) (hi : i.toNat ≤ 10) :
    (rotlE c i).toNat = rotl 11 c.toNat i.toNat ∧ (rotlE c i).toNat < 17592186044416 := by
  have hi' : i ≤ 11 := UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.reduceToNat]; omega)
  have hsub : (11 - i).toNat = 11 - i.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ hi']; rfl
  have hm : (4 * (11 - i)).toNat = 4 * (11 - i.toNat) := by
    rw [UInt64.toNat_mul, hsub, ut4]
    exact Nat.mod_eq_of_lt (by omega)
  have he : (4 * i).toNat = 4 * i.toNat := by
    rw [UInt64.toNat_mul, ut4]
    exact Nat.mod_eq_of_lt (by omega)
  have p1 : ((1 : UInt64) <<< (4 * (11 - i))).toNat = 2 ^ (4 * (11 - i.toNat)) := by
    rw [shl1_toNat _ (by rw [hm]; omega), hm]
  have p2 : ((1 : UInt64) <<< (4 * i)).toNat = 2 ^ (4 * i.toNat) := by
    rw [shl1_toNat _ (by rw [he]; omega), he]
  have h44 : (17592186044416 : Nat) = 2 ^ (4 * (11 - i.toNat)) * 2 ^ (4 * i.toNat) := by
    rw [← Nat.pow_add, show 4 * (11 - i.toNat) + 4 * i.toNat = 44 by omega]
  have hc' : c.toNat < 2 ^ (4 * (11 - i.toNat)) * 2 ^ (4 * i.toNat) := h44 ▸ hc
  have hr := rot_lt hc'
  rw [← h44] at hr
  have hr0 : c.toNat % 2 ^ (4 * (11 - i.toNat)) * 2 ^ (4 * i.toNat) < 17592186044416 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hr
  rw [rotl11, pw_eq, pw_eq]
  unfold rotlE
  rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, UInt64.toNat_div, p1, p2,
    Nat.mod_eq_of_lt (lt64 hr0), Nat.mod_eq_of_lt (lt64 hr)]
  exact ⟨rfl, hr⟩

theorem canon11 (c : Nat) : canon 11 c = rotl 11 c (10 - pos 11 c) := rfl

theorem canonE_toNat (c : UInt64) (hc : c.toNat < 17592186044416) :
    (canonE c).toNat = canon 11 c.toNat ∧ (canonE c).toNat < 17592186044416 := by
  have hi : (if 10 ≤ posE c then (0 : UInt64) else 10 - posE c).toNat = 10 - pos 11 c.toNat := by
    rw [← posE_toNat]
    by_cases h : (10 : UInt64) ≤ posE c
    · rw [if_pos h]
      have := UInt64.le_iff_toNat_le.mp h
      simp only [UInt64.reduceToNat] at this ⊢
      omega
    · have h2 : posE c ≤ 10 := by
        apply UInt64.le_iff_toNat_le.mpr
        have h3 : ¬ (10 : UInt64).toNat ≤ (posE c).toNat := fun h4 => h (UInt64.le_iff_toNat_le.mpr h4)
        simp only [UInt64.reduceToNat] at h3 ⊢
        omega
      rw [if_neg h, UInt64.toNat_sub_of_le _ _ h2]
      rfl
  have h := rotlE_toNat c (if 10 ≤ posE c then (0 : UInt64) else 10 - posE c) hc (by rw [hi]; omega)
  rw [hi] at h
  rw [canon11]
  exact h

/-! ### The six entries after an exit -/

theorem seam_toNat (base u v w : UInt64) (hb : base.toNat + 4096 ≤ 17592186044416) (hu : u.toNat < 16)
    (hv : v.toNat < 16) (hw : w.toNat < 16) :
    (base + (u * 256 + v * 16 + w)).toNat = base.toNat + (u.toNat * 256 + v.toNat * 16 + w.toNat) ∧
      (base + (u * 256 + v * 16 + w)).toNat < 17592186044416 := by
  have b1 : u.toNat * 256 < 4096 := by omega
  have b2 : v.toNat * 16 < 256 := by omega
  have b3 : u.toNat * 256 + v.toNat * 16 < 4096 := by omega
  have b4 : u.toNat * 256 + v.toNat * 16 + w.toNat < 4096 := by omega
  have b5 : base.toNat + (u.toNat * 256 + v.toNat * 16 + w.toNat) < 17592186044416 := by omega
  have e256 : (256 : UInt64).toNat = 256 := rfl
  have e16 : (16 : UInt64).toNat = 16 := rfl
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mul, e256, e16,
    Nat.mod_eq_of_lt (lt64 (Nat.lt_trans b1 (by decide))), Nat.mod_eq_of_lt (lt64 (Nat.lt_trans b2 (by decide))),
    Nat.mod_eq_of_lt (lt64 (Nat.lt_trans b3 (by decide))), Nat.mod_eq_of_lt (lt64 (Nat.lt_trans b4 (by decide))),
    Nat.mod_eq_of_lt (lt64 b5)]
  exact ⟨rfl, b5⟩

theorem seamParts (y : UInt64) (h : y.toNat < 17592186044416) :
    ((y % 4294967296) * 4096).toNat = Nat.mul (Nat.mod y.toNat (pw (Nat.sub 11 3))) 4096 ∧
    ((y % 4294967296) * 4096).toNat + 4096 ≤ 17592186044416 ∧
    (y / 1099511627776).toNat = Nat.div y.toNat (pw (Nat.sub 11 1)) ∧ (y / 1099511627776).toNat < 16 ∧
    ((y / 68719476736) % 16).toNat = Nat.mod (Nat.div y.toNat (pw (Nat.sub 11 2))) 16 ∧
      ((y / 68719476736) % 16).toNat < 16 ∧
    ((y / 4294967296) % 16).toNat = Nat.mod (Nat.div y.toNat (pw (Nat.sub 11 3))) 16 ∧
      ((y / 4294967296) % 16).toNat < 16 := by
  have b0 : y.toNat % 4294967296 * 4096 + 4096 ≤ 17592186044416 := by omega
  have b1 : y.toNat % 4294967296 * 4096 < 17592186044416 := by omega
  have e1 : ((y % 4294967296) * 4096).toNat = y.toNat % 4294967296 * 4096 := by
    rw [UInt64.toNat_mul, UInt64.toNat_mod]
    exact Nat.mod_eq_of_lt (lt64 b1)
  rw [e1]
  simp only [UInt64.toNat_div, UInt64.toNat_mod, UInt64.reduceToNat]
  refine ⟨rfl, b0, rfl, by omega, rfl, by omega, rfl, by omega⟩

end E11
end SuperpermLowerBounds
