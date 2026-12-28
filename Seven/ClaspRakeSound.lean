import Seven.CanopySound
import Seven.ClaspRake
import Seven.ClaspTallySound

/- When no selected successor remains, marking an entry and restoring its
   previous value has no effect.  This holds even for an empty byte array. -/
namespace SuperpermLowerBounds.MeritJ16.ClaspRake
open FastK16 (baSetU8 baGetU8 lt_ba_size_of_lt_usize u32_sub_one_lt)
open Cedar (Row sweep leg trim)
open Alpine (Bounds prune)
set_option maxHeartbeats 3200000

abbrev Visitor := UInt32 → UInt32 → UInt32 → ByteArray → ByteArray
abbrev TailFn := UInt32 → UInt32 → ByteArray → ByteArray

private theorem unconditional (ctx : MeritJ16Ctx) (visit : Visitor) (pm : UInt8)
    (n D key : UInt32) (tail : TailFn) (neutral : ∀ du M, tail 0 du M = M)
    (mk du : UInt32) (M : ByteArray) :
    leg ctx visit pm n D key tail mk du M =
      let c := key.toUSize
      let o := baGetU8 M c
      if o == pm then M
      else if o != 0 && ctx.bm <= du then M
      else
        let du' := if o != 0 then du + 1 else du
        let M0 := baSetU8 M c pm
        let M1 := if (mk &&& 1) != 0 then visit n D du' M0 else M0
        if M1.usize == 0 then M1
        else
          let M2 := tail (mk >>> 1) du' M1
          if M2.usize == 0 then M2
          else baSetU8 M2 c o := by
  have t (u d : UInt32) (A : ByteArray) :
      (if u != 0 then tail u d A else A) = tail u d A := by
    by_cases h : u = 0
    · simp [h,neutral]
    simp [h]
  unfold leg
  split
  · rename_i e
    simp only [beq_iff_eq] at e
    subst mk
    dsimp only
    split
    · rfl
    split
    · rfl
    rw [ite_eq_right (by decide : ¬ ((0:UInt32) &&& 1) != 0),
      show (0:UInt32) >>> 1 = 0 by decide, neutral]
    split
    · rename_i h
      simpa only [ite_eq_left h] using (SeedJ16.Canopy.rollback M key.toUSize pm).symm
    rename_i h
    simpa only [ite_eq_right h] using (SeedJ16.Canopy.rollback M key.toUSize pm).symm
  simp only [t]

private structure Aligned (g : UInt32) (l r : TailFn) : Prop where
  left : ∀ du M, l 0 du M = M
  right : ∀ du M, r 0 du M = M
  step : ∀ mk du M, l (mk &&& g) du M = r mk du M

def guarded (e : Bounds) (fuel : UInt32) (p : UInt64) (v : Visitor) : Visitor :=
  fun n D d M => if prune e fuel p n then M else v n D d M

private theorem advance {ctx : MeritJ16Ctx} {v : Visitor} {pm : UInt8}
    {e : Bounds} {fuel : UInt32} {p : UInt64} {g n D key : UInt32} {l r : TailFn}
    (bit : g &&& 1 = if prune e fuel p n then 0 else 1) (next : Aligned (g >>> 1) l r) :
    Aligned g (leg ctx v pm n D key l) (leg ctx (guarded e fuel p v) pm n D key r) := by
  refine ⟨by intros; rw [leg]; rfl, by intros; rw [leg]; rfl, ?_⟩
  intro mk du M
  have shift : (mk &&& g) >>> 1 = (mk >>> 1) &&& (g >>> 1) := UInt32.shiftRight_and
  have same (u : UInt32) (B : ByteArray) :
      (if (mk &&& g &&& 1) != 0 then v n D u B else B) =
      (if (mk &&& 1) != 0 then guarded e fuel p v n D u B else B) := by
    exact SeedJ16.Canopy.first (prune e fuel p) n mk g _ _ bit
  rw [unconditional _ _ _ _ _ _ _ next.left, unconditional _ _ _ _ _ _ _ next.right]
  simp only [shift, next.step, same]

private theorem buttons (e : Bounds) (f : UInt32) (p : UInt64) :
    let g := room e f p
    (g &&& 1) = (if prune e f p 5 then 0 else 1) ∧
      ((g >>> 1) &&& 1) = (if prune e f p 4 then 0 else 1) ∧
      ((g >>> 1 >>> 1) &&& 1) = (if prune e f p 3 then 0 else 1) ∧
      ((g >>> 1 >>> 1 >>> 1) &&& 1) = (if prune e f p 2 then 0 else 1) ∧
      ((g >>> 1 >>> 1 >>> 1 >>> 1) &&& 1) = (if prune e f p 1 then 0 else 1) ∧
      ((g >>> 1 >>> 1 >>> 1 >>> 1 >>> 1) &&& 1) = (if prune e f p 0 then 0 else 1) := by
  have t : ∀ a b c d e f : Bool,
      let g : UInt32 := (if a then 0 else 1) ||| (if b then 0 else 2) ||| (if c then 0 else 4) ||| (if d then 0 else 8) ||| (if e then 0 else 16) ||| (if f then 0 else 32)
      (g &&& 1) = (if a then 0 else 1) ∧
      ((g >>> 1) &&& 1) = (if b then 0 else 1) ∧
      ((g >>> 1 >>> 1) &&& 1) = (if c then 0 else 1) ∧
      ((g >>> 1 >>> 1 >>> 1) &&& 1) = (if d then 0 else 1) ∧
      ((g >>> 1 >>> 1 >>> 1 >>> 1) &&& 1) = (if e then 0 else 1) ∧
      ((g >>> 1 >>> 1 >>> 1 >>> 1 >>> 1) &&& 1) = (if f then 0 else 1) := by decide
  by_cases z : f = 0
  · subst f
    simp +decide [room, prune]
  have pos : 0 < f := by
    apply UInt32.lt_iff_toNat_lt.mpr
    change 0 < f.toNat
    apply Nat.pos_of_ne_zero
    intro zz
    apply z
    rw [←show UInt32.ofNat f.toNat = f from UInt32.ofNat_toNat,zz]
    rfl
  simpa +decide [room,z,prune,pos,Alpine.boundAt] using
    t (decide (sndI64 p < e.p5)) (decide (sndI64 p < e.p4)) (decide (sndI64 p < e.p3)) (decide (sndI64 p < e.p2)) (decide (sndI64 p < e.p1)) (decide (sndI64 p < e.p0))

theorem filtered (ctx : MeritJ16Ctx) (v : Visitor) (pm : UInt8) (row : Row)
    (e : Bounds) (f : UInt32) (p : UInt64) (mk du D : UInt32) (M : ByteArray) :
    sweep ctx v pm row (mk &&& room e f p) du D M =
      sweep ctx (guarded e f p v) pm row mk du D M := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := buttons e f p
  have aux : Aligned (room e f p)
      (fun m d A => sweep ctx v pm row m d D A)
      (fun m d A => sweep ctx (guarded e f p v) pm row m d D A) := by
    unfold sweep
    exact (advance h1 (advance h2 (advance h3 (advance h4 (advance h5 (advance h6 ⟨by intros; rfl, by intros; rfl, by intros; rfl⟩))))))
  exact aux.step mk du M

private theorem idle (lim : UInt32) : ∀ (i : UInt32) (A : ByteArray),
    loopU32 lim i (fun _ B => B) A = A := by
  intro i
  induction i using WellFounded.induction
    (InvImage.wf (fun x : UInt32 => lim.toNat - x.toNat) Nat.lt_wfRel.wf)
  rename_i i ih
  intro A
  rw [loopU32]
  split
  · rename_i h
    dsimp only
    split
    · rfl
    exact ih _ (FastK16.u32_add_one_lt_bound h) _
  rfl

private def select (ctx : MeritJ16Ctx) (light : Bool) (prev i q cq : UInt32) (row : Row) (mk : UInt32) :=
  let v := if ctx.js && row.c0 == cq then mk &&& 1 else mk
  if light then trim ctx prev i q row v else v

private theorem distribute (ctx : MeritJ16Ctx) (light : Bool) (prev i q cq : UInt32) (row : Row)
    (mk g : UInt32) :
    select ctx light prev i q cq row (mk &&& g) = select ctx light prev i q cq row mk &&& g := by
  have swap (a b : UInt32) : a &&& g &&& b = a &&& b &&& g := by
    rw [UInt32.and_assoc,UInt32.and_assoc,show g &&& b = b &&& g from UInt32.and_comm g b]
  unfold select trim
  dsimp only
  split_ifs <;> simp only [UInt32.zero_and,swap]

private theorem empty_mask (ctx : MeritJ16Ctx) (light : Bool) (prev i q cq : UInt32) (row : Row) :
    select ctx light prev i q cq row 0 = 0 := by
  unfold select trim
  dsimp only
  split_ifs <;> rfl

private def step (ctx : MeritJ16Ctx) (light : Bool) (backTab : Array Row)
    (prev i q cq cut du : UInt32) (pm : UInt8) (v : Visitor) (mk : UInt32) (D : UInt32)
    (A : ByteArray) :=
  let row := Cedar.fetch ctx backTab D
  let emk := select ctx light prev i q cq row mk
  if D == cut || emk == 0 then A else sweep ctx v pm row emk du D A

private theorem clear (ctx : MeritJ16Ctx) (light : Bool) (backTab : Array Row)
    (prev i q cq cut du : UInt32) (pm : UInt8) (v : Visitor) (D : UInt32) (A : ByteArray) :
    step ctx light backTab prev i q cq cut du pm v 0 D A = A := by
  simp [step,empty_mask]

private theorem checked (ctx : MeritJ16Ctx) (light : Bool) (backTab : Array Row)
    (prev i q cq cut du : UInt32) (pm : UInt8) (v : Visitor)
    (e : Bounds) (f : UInt32) (p : UInt64) (mk D : UInt32) (A : ByteArray) :
    step ctx light backTab prev i q cq cut du pm v (mk &&& room e f p) D A =
      step ctx light backTab prev i q cq cut du pm (guarded e f p v) mk D A := by
  unfold step
  dsimp only
  rw [distribute]
  generalize select _ _ _ _ _ _ _ _ = g
  by_cases cutNow : D == cut
  · simp [cutNow]
  simp only [Bool.or_eq_true,cutNow,Bool.false_eq_true,false_or,beq_iff_eq]
  by_cases z : g = 0
  · simp [z]
  rw [ite_eq_right z,←filtered]
  split
  · rename_i lo
    rw [lo]
    rfl
  rfl

private theorem span (ctx : MeritJ16Ctx) (light : Bool) (backTab : Array Row)
    (prev i q cq cut du : UInt32) (pm : UInt8) (v : Visitor)
    (e : Bounds) (f : UInt32) (p : UInt64) (mk lim : UInt32) (pick : UInt32 → UInt32) (A : ByteArray) :
    (if mk &&& room e f p == 0 then A else
      loopU32 lim 0 (fun j => step ctx light backTab prev i q cq cut du pm v (mk &&& room e f p) (pick j)) A)
      = loopU32 lim 0 (fun j => step ctx light backTab prev i q cq cut du pm (guarded e f p v) mk (pick j)) A := by
  have E : (fun j B => step ctx light backTab prev i q cq cut du pm (guarded e f p v) mk (pick j) B) =
      fun j B => step ctx light backTab prev i q cq cut du pm v (mk &&& room e f p) (pick j) B :=
    funext fun _ => funext fun _ => (checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
  rw [E]
  split
  · rename_i z
    rw [beq_iff_eq] at z
    rw [z]
    have h : (fun j => step ctx light backTab prev i q cq cut du pm v 0 (pick j)) = fun _ B => B :=
      funext fun _ => funext fun _ => clear _ _ _ _ _ _ _ _ _ _ _ _ _
    rw [h,idle]
  rfl

open FastK16 (baGetU16)

private theorem batch3 (ctx : MeritJ16Ctx) (tab : Array Row)
    (prev i q cq cut du : UInt32) (pm : UInt8) (v : Visitor)
    (e : Bounds) (f : UInt32) (p : UInt64) (mk : UInt32) (A : ByteArray) :
    (if mk &&& room e f p == 0 then A else
      loopU32 6 0 (fun j B =>
      let D := baGetU16 ctx.s3BA (q.toUSize * 6 + j.toUSize)
      let row := Cedar.fetch ctx tab D
      let g := trim ctx prev i q row (if ctx.js && row.c0 == cq then (mk &&& room e f p) &&& 1 else (mk &&& room e f p))
      if D == cut || g == 0 then B else sweep ctx v pm row g du D B) A)
    = loopU32 6 0 (fun j B =>
      let D := baGetU16 ctx.s3BA (q.toUSize * 6 + j.toUSize)
      let row := Cedar.fetch ctx tab D
      let g := trim ctx prev i q row (if ctx.js && row.c0 == cq then mk &&& 1 else mk)
      if D == cut || g == 0 then B else sweep ctx (guarded e f p v) pm row g du D B) A :=
  span ctx true tab prev i q cq cut du pm v e f p mk 6
    (fun j => baGetU16 ctx.s3BA (q.toUSize * 6 + j.toUSize)) A

private theorem batch4 (ctx : MeritJ16Ctx) (tab : Array Row)
    (q cq cut du : UInt32) (pm : UInt8) (v : Visitor)
    (e : Bounds) (f : UInt32) (p : UInt64) (mk : UInt32) (A : ByteArray) :
    (if mk &&& room e f p == 0 then A else
      loopU32 24 0 (fun j B =>
      let D := baGetU16 ctx.s4BA (q.toUSize * 24 + j.toUSize)
      let row := Cedar.fetch ctx tab D
      let g := if ctx.js && row.c0 == cq then (mk &&& room e f p) &&& 1 else (mk &&& room e f p)
      if D == cut || g == 0 then B else sweep ctx v pm row g du D B) A)
    = loopU32 24 0 (fun j B =>
      let D := baGetU16 ctx.s4BA (q.toUSize * 24 + j.toUSize)
      let row := Cedar.fetch ctx tab D
      let g := if ctx.js && row.c0 == cq then mk &&& 1 else mk
      if D == cut || g == 0 then B else sweep ctx (guarded e f p v) pm row g du D B) A :=
  span ctx false tab 0 0 q cq cut du pm v e f p mk 24
    (fun j => baGetU16 ctx.s4BA (q.toUSize * 24 + j.toUSize)) A

set_option maxHeartbeats 9600000 in
theorem compare_go (ctx : MeritJ16Ctx) (tab : ClaspTally.Table) (backTab : Array Row) (fuel : UInt32) :
    ∀ a0 a1 a2 a3 prev, go ctx tab backTab a0 a1 a2 a3 prev fuel =
      ClaspTally.go ctx tab backTab a0 a1 a2 a3 prev fuel := by
  induction fuel using WellFounded.induction (InvImage.wf UInt32.toNat Nat.lt_wfRel.wf)
  rename_i fuel ih
  intro a0 a1 a2 a3 prev
  funext st am pMM M
  rw [go,ClaspTally.go]
  by_cases hf : fuel > 0
  · rw [dite_eq_left hf,dite_eq_left hf]
    have hrec := ih (fuel - 1) (u32_sub_one_lt hf)
    simp (maxSteps := 120000) only [hrec,batch3,batch4]
    rfl
  rw [dite_eq_right hf,dite_eq_right hf]

theorem part_eq (bj : BuiltJoint) : runJointPart bj = ClaspWallet.runJointPart bj := by
  rw [← ClaspTally.part_eq]
  funext tp
  simp only [runJointPart,ClaspTally.runJointPart,compare_go]

theorem search_eq : jSearch = ClaspWallet.jSearch := by
  funext caps PRl specs R V W bm fuel gs js pa pb
  simp only [jSearch,ClaspWallet.jSearch,part_eq]

end SuperpermLowerBounds.MeritJ16.ClaspRake
