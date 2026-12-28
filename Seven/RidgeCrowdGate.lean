import Seven.RidgeCrowd
import Seven.RidgeSiloSound

namespace SuperpermLowerBounds.MeritJ16.RidgeCrowd
open FastK16 (baGetU8 baSetU8 lt_ba_size_of_lt_usize)
open FastSound (baSetU8_size)
open Cedar (Row sweep leg)
set_option maxHeartbeats 3200000

open SeedJ16.Canopy (rollback)

private theorem persistent (M : ByteArray) (i j : USize) (pm : UInt8) (hp : pm ≠ 0)
    (h : baGetU8 M j ≠ 0) : baGetU8 (baSetU8 M i pm) j ≠ 0 := by
  by_cases hi : i < M.usize
  · have us : (baSetU8 M i pm).usize = M.usize := by
      change USize.ofNat (baSetU8 M i pm).size = USize.ofNat M.size
      rw [baSetU8_size]
    unfold baGetU8 at h ⊢
    by_cases hj : j < M.usize
    · have h' : j < (baSetU8 M i pm).usize := by rw [us]; exact hj
      rw [dite_eq_left hj] at h
      rw [dite_eq_left h']
      change M.data[j.toNat]'(lt_ba_size_of_lt_usize hj) ≠ 0 at h
      have idx : j.toNat < (M.data.set i.toNat pm (lt_ba_size_of_lt_usize hi)).size := by
        rw [Array.size_set]; exact lt_ba_size_of_lt_usize hj
      simp only [baSetU8, dite_eq_left hi]
      change (M.data.set i.toNat pm (lt_ba_size_of_lt_usize hi))[j.toNat]'idx ≠ 0
      rw [Array.getElem_set]
      split
      · exact hp
      · exact h
    · rw [dite_eq_right hj] at h
      exact False.elim (h rfl)
  · rw [baSetU8, dite_eq_right hi]
    exact h

private def count (M : ByteArray) : List UInt32 → Nat
  | [] => 0
  | j :: js => (if baGetU8 M j.toUSize = 0 then 0 else 1) + count M js

private theorem mono (M : ByteArray) (i : USize) (pm : UInt8) (hp : pm ≠ 0)
    (js : List UInt32) : count M js ≤ count (baSetU8 M i pm) js := by
  induction js with
  | nil => exact Nat.le_refl _
  | cons j js ih =>
    rw [count, count]
    refine Nat.add_le_add ?_ ih
    by_cases h : baGetU8 M j.toUSize = 0
    · rw [ite_eq_left h]; exact Nat.zero_le _
    · rw [ite_eq_right h, ite_eq_right (persistent M i j.toUSize pm hp h)]

abbrev Visitor := UInt32 → UInt32 → UInt32 → ByteArray → ByteArray
abbrev TailFn := UInt32 → UInt32 → ByteArray → ByteArray

private def Refuses (f : TailFn) (ks : List UInt32) (mk : UInt32) : Prop :=
  ∀ du M, du ≤ 1 → 2 ≤ du.toNat + count M ks → f mk du M = M

private theorem next (ctx : MeritJ16Ctx) (visit : Visitor) (pm : UInt8)
    (n D key : UInt32) (tail : TailFn) (ks : List UInt32) (mk : UInt32)
    (hb : ctx.bm ≤ 1) (hp : pm ≠ 0) (hn : mk ≠ 0) (hm : mk &&& 1 = 0)
    (hx : mk >>> 1 ≠ 0) (ih : Refuses tail ks (mk >>> 1)) :
    Refuses (leg ctx visit pm n D key tail) (key :: ks) mk := by
  intro du M hd hc
  rw [count] at hc
  let c := key.toUSize
  let o := baGetU8 M c
  let du' := if o ≠ 0 then du + 1 else du
  let M' := baSetU8 M c pm
  have grow := mono M c pm hp ks
  have win : ¬(o != 0 && ctx.bm ≤ du) = true → tail (mk >>> 1) du' M' = M' := by
    intro ok
    apply ih
    · by_cases ho : o = 0
      · simpa [du', ho] using hd
      · simp [ho] at ok
        have dz : du = 0 := by
          have notle : ¬ctx.bm ≤ du := by simpa using ok
          have b := UInt32.le_iff_toNat_le.mp hb
          have d : ¬ctx.bm.toNat ≤ du.toNat := fun h => notle (UInt32.le_iff_toNat_le.mpr h)
          change ctx.bm.toNat ≤ 1 at b
          exact UInt32.toNat_inj.mp (by change du.toNat = 0; omega)
        simp [du', ho, dz]
    · change 2 ≤ du.toNat + ((if o = 0 then 0 else 1) + count M ks) at hc
      change count M ks ≤ count M' ks at grow
      by_cases ho : o = 0
      · simp [ho] at hc
        simp [du', ho]
        omega
      · simp [ho] at ok
        have dz : du = 0 := by
          have notle : ¬ctx.bm ≤ du := by simpa using ok
          have b := UInt32.le_iff_toNat_le.mp hb
          have d : ¬ctx.bm.toNat ≤ du.toNat := fun h => notle (UInt32.le_iff_toNat_le.mpr h)
          change ctx.bm.toNat ≤ 1 at b
          exact UInt32.toNat_inj.mp (by change du.toNat = 0; omega)
        simp [ho,dz] at hc
        simp [du',ho,dz]
        omega
  unfold leg
  simp only [beq_iff_eq, ite_eq_right hn, hm, bne_self_eq_false, Bool.false_eq_true,
    ite_false, bne_iff_ne, ite_eq_left hx]
  split
  · rfl
  · split
    · rfl
    · rename_i ok
      have eq := win (by simpa only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] using ok)
      change (if M'.usize = 0 then M' else
        if (tail (mk >>> 1) du' M').usize = 0 then tail (mk >>> 1) du' M'
        else baSetU8 (tail (mk >>> 1) du' M') c o) = M
      rw [eq]
      have r := rollback M c pm
      by_cases h : (baSetU8 M c pm).usize = 0
      · rw [ite_eq_left h]
        simpa only [beq_iff_eq, ite_eq_left h] using r
      · rw [ite_eq_right h]
        simpa only [beq_iff_eq] using r

private theorem last (ctx : MeritJ16Ctx) (visit : Visitor) (pm : UInt8)
    (n D key : UInt32) (tail : TailFn) (hb : ctx.bm ≤ 1) :
    Refuses (leg ctx visit pm n D key tail) [key] 1 := by
  intro du M hd hc
  rw [count, count] at hc
  have hd' := UInt32.le_iff_toNat_le.mp hd
  change du.toNat ≤ 1 at hd'
  have nz : baGetU8 M key.toUSize ≠ 0 := by
    intro eq
    rw [ite_eq_left eq] at hc
    omega
  rw [ite_eq_right nz] at hc
  have dz : du = 1 := UInt32.toNat_inj.mp (by change du.toNat = 1; omega)
  simp [leg,dz,nz,hb]

private theorem plenty (row : Row) (M : ByteArray) (hc : crowded row M = true) :
    2 ≤ count M [row.c0,row.c1,row.c2,row.c3,row.c4,row.c5] := by
  simp only [crowded, occupied, beq_iff_eq] at hc
  simp only [count]
  split_ifs at * <;> first | decide | contradiction

theorem prune (ctx : MeritJ16Ctx) (visit : Visitor) (pm : UInt8) (row : Row)
    (mk du D : UInt32) (M : ByteArray) :
    (if (mk == 32 && ctx.bm ≤ 1 && du ≤ 1 && pm != 0) && crowded row M then M
     else sweep ctx visit pm row mk du D M) = sweep ctx visit pm row mk du D M := by
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨rfl,hb⟩,hd⟩,hp⟩,hc⟩ := h
    have hh := plenty row M hc
    have q : Refuses (fun mk du M => sweep ctx visit pm row mk du D M)
        [row.c0,row.c1,row.c2,row.c3,row.c4,row.c5] 32 := by
      unfold sweep
      dsimp only
      apply next _ _ _ _ _ _ _ _ _ hb hp (by decide) (by decide) (by decide)
      apply next _ _ _ _ _ _ _ _ _ hb hp (by decide) (by decide) (by decide)
      apply next _ _ _ _ _ _ _ _ _ hb hp (by decide) (by decide) (by decide)
      apply next _ _ _ _ _ _ _ _ _ hb hp (by decide) (by decide) (by decide)
      apply next _ _ _ _ _ _ _ _ _ hb hp (by decide) (by decide) (by decide)
      exact last _ _ _ _ _ _ _ hb
    exact (q du M hd (Nat.le_trans hh (Nat.le_add_left _ _))).symm
  · rfl

end SuperpermLowerBounds.MeritJ16.RidgeCrowd
