import Seven.CanopyGo
import Seven.SummitSound
import LowerBounds.FastCommonSound
import LowerBounds.J15Sound

namespace SuperpermLowerBounds.SeedJ16.Canopy
open FastK16 (baGetU8 baSetU8 baGetU16 lt_ba_size_of_lt_usize u32_sub_one_lt)
open FastSound (ba_uget_eq_get! baSetU8_size)
open Summit (Bounds prune)
set_option maxHeartbeats 3200000

theorem written {M : ByteArray} {i : USize} {v : UInt8} (h : i < M.usize) :
    baSetU8 M i v = M.set! i.toNat v := by
  have hi := lt_ba_size_of_lt_usize h
  unfold baSetU8
  rw [dite_eq_left h]
  change ByteArray.mk (M.data.set i.toNat v _) = ByteArray.mk (M.data.setIfInBounds i.toNat v)
  congr 1
  simp [Array.setIfInBounds,hi]

theorem rollback (M : ByteArray) (i : USize) (v : UInt8) :
    (if (baSetU8 M i v).usize == 0 then baSetU8 M i v
     else baSetU8 (baSetU8 M i v) i (baGetU8 M i)) = M := by
  by_cases h : i < M.usize
  · have us : (baSetU8 M i v).usize = M.usize := by
      change USize.ofNat (baSetU8 M i v).size = USize.ofNat M.size
      rw [baSetU8_size]
    have h' : i < (baSetU8 M i v).usize := by rw [us]; exact h
    have ne : ¬((baSetU8 M i v).usize == 0) = true := by
      intro q
      rw [beq_iff_eq.mp q] at h'
      exact USize.not_lt_zero h'
    have r : baGetU8 M i = M.get! i.toNat := by
      unfold baGetU8
      rw [dite_eq_left h]
      exact ba_uget_eq_get! _
    rw [ite_eq_right ne, written h',written h,r]
    exact J15.set!_restore _ _ _
  · have e : ∀ a, baSetU8 M i a = M := by
      intro a
      unfold baSetU8
      rw [dite_eq_right h]
    simp only [e,ite_self]

theorem walk_zero (ctx : SeedJ16Ctx) (visit : UInt32 → UInt32 → UInt32 → ByteArray → ByteArray)
    (pm : UInt8) (rem du D : UInt32) (M : ByteArray) :
    walkJFast ctx visit pm rem 0 du D M = M := by
  rw [walkJFast]
  split
  · rfl
  · rfl

theorem walk_tail (ctx : SeedJ16Ctx) (visit : UInt32 → UInt32 → UInt32 → ByteArray → ByteArray)
    (pm : UInt8) (rem mk du D : UInt32) (M : ByteArray) :
    (if mk != 0 then walkJFast ctx visit pm rem mk du D M else M) =
      walkJFast ctx visit pm rem mk du D M := by
  by_cases h : mk = 0
  · subst mk
    rw [walk_zero]
    rfl
  · have ne : (mk != 0) = true := bne_iff_ne.mpr h
    rw [ite_eq_left ne]

theorem walk_step (ctx : SeedJ16Ctx) (visit : UInt32 → UInt32 → UInt32 → ByteArray → ByteArray)
    (pm : UInt8) (rem mk du D : UInt32) (M : ByteArray) (hr : rem > 0) :
    walkJFast ctx visit pm rem mk du D M =
      let c := (baGetU16 ctx.ciBA D.toUSize).toUSize
      let o := baGetU8 M c
      if o == pm then M
      else if o != 0 && ctx.bm <= du then M
      else
        let du' := if o != 0 then du + 1 else du
        let n := rem - 1
        let M0 := baSetU8 M c pm
        let M1 := if (mk &&& 1) != 0 then visit n D du' M0 else M0
        if M1.usize == 0 then M1
        else
          let M2 := walkJFast ctx visit pm n (mk >>> 1) du' (baGetU16 ctx.nxtBA D.toUSize) M1
          if M2.usize == 0 then M2 else baSetU8 M2 c o := by
  by_cases h : (mk == 0) = true
  · have eq := beq_iff_eq.mp h
    subst mk
    simp only [walk_zero, UInt32.zero_and, UInt32.zero_shiftRight, bne_self_eq_false, Bool.false_eq_true,
      ite_false]
    split
    · rfl
    split
    · rfl
    have ok := rollback M (baGetU16 ctx.ciBA D.toUSize).toUSize pm
    split
    · rename_i h0
      rw [ite_eq_left h0] at ok
      exact ok.symm
    · rename_i h0
      rw [ite_eq_right h0] at ok
      exact ok.symm
  · rw [walkJFast, dite_eq_left hr, ite_eq_right h]
    simp only [walk_tail]

def Allows (off : UInt32 → Bool) : Nat → UInt32 → Prop
  | 0, _ => True
  | n+1,m => m &&& 1 = (if off (UInt32.ofNat n) then 0 else 1) ∧ Allows off n (m >>> 1)

theorem flags : ∀ (x0 x1 x2 x3 x4 x5 : Bool),
    let m := (pushBit (pushBit (pushBit (pushBit (pushBit (pushBit 0 x0) x1) x2) x3) x4) x5)
    (m) &&& 1 = (if x5 then (0 : UInt32) else 1) ∧
    (m >>> 1) &&& 1 = (if x4 then (0 : UInt32) else 1) ∧
    (m >>> 1 >>> 1) &&& 1 = (if x3 then (0 : UInt32) else 1) ∧
    (m >>> 1 >>> 1 >>> 1) &&& 1 = (if x2 then (0 : UInt32) else 1) ∧
    (m >>> 1 >>> 1 >>> 1 >>> 1) &&& 1 = (if x1 then (0 : UInt32) else 1) ∧
    (m >>> 1 >>> 1 >>> 1 >>> 1 >>> 1) &&& 1 = (if x0 then (0 : UInt32) else 1) ∧
    True := by
  decide +kernel

theorem mask_ok (e : Bounds) (fuel : UInt32) (p : UInt64) :
    Allows (prune e fuel p) 6 (mask e fuel p) := by
  let f := prune e fuel p
  exact flags (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)

theorem first (off : UInt32 → Bool) (n mk m : UInt32) (A B : ByteArray)
    (h : m &&& 1 = if off n then 0 else 1) :
    (if ((mk &&& m) &&& 1) != 0 then A else B) =
      (if (mk &&& 1) != 0 then (if off n then B else A) else B) := by
  rw [UInt32.and_assoc,h]
  cases off n
  · rfl
  · simp only [ite_true,UInt32.and_zero,bne_self_eq_false,Bool.false_eq_true,ite_false,ite_self]

theorem walk (ctx : SeedJ16Ctx) (visit : UInt32 → UInt32 → UInt32 → ByteArray → ByteArray)
    (pm : UInt8) (off : UInt32 → Bool) (r : Nat) (m mk du D : UInt32) (M : ByteArray)
    (hr : r ≤ 6) (h : Allows off r m) :
    walkJFast ctx visit pm (UInt32.ofNat r) (mk &&& m) du D M =
      walkJFast ctx (fun n e t B => if off n then B else visit n e t B) pm
        (UInt32.ofNat r) mk du D M := by
  induction r generalizing m mk du D M
  · rw [walkJFast,walkJFast]
    rfl
  rename_i n ih
  have pos : UInt32.ofNat (n+1) > 0 := by
    change 0 < (UInt32.ofNat (n+1)).toNat
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega
  have down : UInt32.ofNat (n+1) - 1 = UInt32.ofNat n := by
    rw [UInt32.ofNat_add]
    exact UInt32.add_sub_cancel _ _
  obtain ⟨low,tail⟩ := h
  rw [walk_step _ _ _ _ _ _ _ _ pos,walk_step _ _ _ _ _ _ _ _ pos]
  simp only [down,UInt32.shiftRight_and,first off _ _ _ _ _ low,ih _ _ _ _ _ (by omega) tail]

theorem walk_eq (ctx : SeedJ16Ctx) (visit : UInt32 → UInt32 → UInt32 → ByteArray → ByteArray)
    (pm : UInt8) (mk : UInt32) (e : Bounds) (fuel : UInt32) (p : UInt64)
    (du D : UInt32) (M : ByteArray) :
    walkJFast ctx visit pm 6 (mk &&& mask e fuel p) du D M =
      walkJFast ctx (fun n q t B => if prune e fuel p n then B else visit n q t B)
        pm 6 mk du D M := by
  exact walk ctx visit pm _ 6 _ mk du D M (by decide) (mask_ok e fuel p)

theorem go_eq (ctx : SeedJ16Ctx) (tabs : Summit.Tables) (tab : Summit.Table)
    (a0 a1 a2 a3 prev fuel : UInt32) :
    go ctx tabs tab a0 a1 a2 a3 prev fuel = Summit.go ctx tabs tab a0 a1 a2 a3 prev fuel := by
  induction fuel using WellFounded.induction (InvImage.wf UInt32.toNat Nat.lt_wfRel.wf)
    generalizing tab a0 a1 a2 a3 prev
  rename_i fuel ih
  funext st am pMM M
  rw [Summit.go,go]
  by_cases hf : fuel > 0
  · have hrec := ih (fuel - 1) (u32_sub_one_lt hf)
    simp only [dite_eq_left hf,hrec,walk_eq]
  · simp only [dite_eq_right hf]

theorem part_eq (bj : BuiltJoint) : runJointPart bj = Summit.runJointPart bj := by
  funext tp
  simp only [runJointPart,Summit.runJointPart,go_eq]

theorem search_eq : jSearch = Fuse.jSearch := by
  rw [← Summit.search_eq]
  funext caps PRl specs R V W bm fuel gs js pa pb
  simp only [jSearch, Summit.jSearch, part_eq]

end SuperpermLowerBounds.SeedJ16.Canopy
