import Seven.SummitGo
import Seven.PriceASound

namespace SuperpermLowerBounds.SeedJ16.Summit
open FastK16 (baGetU8 baSetU8 baGetU16 baGetI64 packU16Arr packI64Arr u32_sub_one_lt)
set_option maxHeartbeats 3200000

theorem signed {f z mn mx cn : Int64} (h2 : z ≤ f) (h3 : f ≤ ceilV)
    (h4 : floorV ≤ mn) (h5 : mn ≤ z) (h6 : z ≤ mx) (h7 : mx < cn) (h8 : cn ≤ ceilV) :
    mx + mn - f < cn := by
  have lv : floorV.toInt = -1099511627776 := by decide
  have uv : ceilV.toInt = 1099511627776 := by decide
  simp only [Int64.le_iff_toInt_le,Int64.lt_iff_toInt_lt,Int64.toInt_sub,Int64.toInt_add] at *
  rw [Int.bmod_eq_of_le (n:=mx.toInt + mn.toInt) (by omega) (by omega)]
  rw [Int.bmod_eq_of_le (by omega) (by omega)]
  omega

theorem shadow {x y f z cn ar : Int64} (hx : floorV ≤ x) (hy : floorV ≤ y)
    (less : y < barrier f z cn ar) :
    let mn := if x < z then x else z
    let mx := if y > z then y else z
    mn < 0 ∧ mx + mn - f < cn ∧ mn < ar := by
  unfold barrier at less
  split at less
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hz,zf⟩,fz⟩,fc⟩,za⟩,cp⟩,cc⟩ := h
    have low : floorV ≤ (if x < z then x else z) := by split <;> assumption
    have up : (if x < z then x else z) ≤ z := by
      split
      · exact Int64.le_of_lt (by assumption)
      · exact Int64.le_refl _
    have low' : z ≤ (if y > z then y else z) := by
      split
      · exact Int64.le_of_lt (by assumption)
      · exact Int64.le_refl _
    have up' : (if y > z then y else z) < cn := by
      split
      · exact less
      · exact Int64.lt_trans hz cp
    exact ⟨Int64.lt_of_le_of_lt up hz, signed zf fc low up low' up' cc, Int64.lt_of_le_of_lt up za⟩
  · exact False.elim (Int64.not_lt.mpr hy less)

theorem price_false (ctx : SeedJ16Ctx) (kind : UInt32) (f x y : Int64)
    (tl : UInt32) (need : Int64) (om : UInt32) (hx : floorV ≤ x) (hy : floorV ≤ y)
    (p : y < price ctx kind f tl need om) :
    prevOkFast ctx kind f x y tl need om = false := by
  unfold price at p
  unfold prevOkFast
  split at p
  · rename_i h
    obtain ⟨neg,low,last⟩ := shadow hx hy p
    simp only [h, ite_true, Int64.not_le.mpr neg, Int64.not_le.mpr low, Int64.not_le.mpr last,
      decide_false,ite_false]
  · rename_i h
    obtain ⟨neg,low,last⟩ := shadow hx hy p
    simp only [ite_eq_right h, Int64.not_le.mpr neg, Int64.not_le.mpr low, Int64.not_le.mpr last,
      decide_false,ite_false]

theorem low_both {y u z : Int64} (h : y < if u ≤ z then u else z) : y < u ∧ y < z := by
  split at h
  · rename_i hle
    exact ⟨h,Int64.lt_of_lt_of_le h hle⟩
  · rename_i hgt
    exact ⟨Int64.lt_trans h (Int64.not_le.mp hgt),h⟩

theorem fee_dead (ctx : SeedJ16Ctx) (i t r d : UInt32) (a : Int64) (b : UInt32) (x y : Int64)
    (hx : floorV ≤ x) (hy : floorV ≤ y) (p : y < fee ctx i t r d a b) :
    let c := getKd ctx i
    let v := vOfFast t r d
    let w := b - (d + 6 * t)
    compOkFast ctx i a w v true = false ∧
    (k3OkFast ctx i c t r d a b w v && xrFast ctx 0 i c t r d a b x y) = false ∧
    (k4OkFast ctx i c t a w v && xrFast ctx 1 i c t r d a b x y) = false := by
  unfold fee at p
  dsimp only at p ⊢
  split at p
  · rename_i h
    obtain ⟨hit,early⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h3,h4⟩ := low_both p
    rw [Bool.not_eq_true'] at early
    refine ⟨early, ?_, ?_⟩
    · split at h3
      · have dead := price_false _ _ _ _ _ _ _ _ hx hy h3
        simp only [xrFast, hit, ite_true, dead, Bool.not_false, Bool.and_false]
      · rename_i hn
        exact Bool.and_eq_false_iff.mpr (Or.inl ((Bool.not_eq_true _).mp hn))
    · split at h4
      · have dead := price_false _ _ _ _ _ _ _ _ hx hy h4
        simp only [xrFast, hit, ite_true, dead, Bool.not_false, Bool.and_false]
      · rename_i hn
        exact Bool.and_eq_false_iff.mpr (Or.inl ((Bool.not_eq_true _).mp hn))
  · exact False.elim (Int64.not_lt.mpr hy p)

theorem floor_pair (p : UInt64) : floorV ≤ fstI64 p ∧ floorV ≤ sndI64 p := by
  have lv : floorV.toInt = -1099511627776 := by decide
  simp only [Int64.le_iff_toInt_le, fstI64,sndI64,Int32.toInt_toInt64,lv]
  exact ⟨Int.le_trans (by decide : (-1099511627776 : Int) ≤ -2 ^ 31) (Int32.le_toInt _),
    Int.le_trans (by decide : (-1099511627776 : Int) ≤ -2 ^ 31) (Int32.le_toInt _)⟩

theorem comp_none {ctx : SeedJ16Ctx} {i : UInt32} {a : Int64} {w : UInt32} {v : Int64}
    (h : compOkFast ctx i a w v true = false) (z : Bool) :
    compOkFast ctx i a w v z = false := by
  unfold compOkFast at h ⊢
  split at h
  · rename_i h1
    rw [ite_eq_left h1]
    exact h
  · rename_i h1
    rw [ite_eq_right h1]
    simp only [Bool.and_true] at h
    rw [h]
    rfl

theorem dead (ctx : SeedJ16Ctx) (a0 a1 a2 a3 prev fuel : UInt32) (st am p : UInt64)
    (M : ByteArray) (hf : fuel > 0) (h : sndI64 p < required ctx st am) :
    Fuse.go ctx a0 a1 a2 a3 prev fuel st am p M = M := by
  obtain ⟨hx,hy⟩ := floor_pair p
  unfold required at h
  obtain ⟨done0,l,r⟩ := fee_dead _ _ _ _ _ _ _ _ _ hx hy h
  rw [Fuse.go]
  simp only [dite_eq_left hf,comp_none done0,l,r,Bool.false_and,Bool.false_eq_true,ite_false,ite_self]

theorem low_bits (i t r d b du z q : UInt32) (j : Nat) (hj : j < 32) :
    (packSt i t r d b du z q).toBitVec.getLsbD j =
    (packSt i t r d b 0 0 0).toBitVec.getLsbD j := by
  let a := i.toUInt64 ||| t.toUInt64 <<< 4 ||| r.toUInt64 <<< 8 ||| d.toUInt64 <<< 16 ||| b.toUInt64 <<< 24
  change (a ||| du.toUInt64 <<< 32 ||| z.toUInt64 <<< 36 ||| q.toUInt64 <<< 49).toBitVec.getLsbD j =
    (a ||| (0 : UInt32).toUInt64 <<< 32 ||| (0 : UInt32).toUInt64 <<< 36 |||
      (0 : UInt32).toUInt64 <<< 49).toBitVec.getLsbD j
  simp only [UInt64.toBitVec_or,BitVec.getLsbD_or,UInt64.toBitVec_shiftLeft]
  change (a.toBitVec.getLsbD j || (du.toUInt64.toBitVec <<< (32 : Nat)).getLsbD j ||
      (z.toUInt64.toBitVec <<< (36 : Nat)).getLsbD j ||
      (q.toUInt64.toBitVec <<< (49 : Nat)).getLsbD j) =
    (a.toBitVec.getLsbD j || ((0 : UInt32).toUInt64.toBitVec <<< (32 : Nat)).getLsbD j ||
      ((0 : UInt32).toUInt64.toBitVec <<< (36 : Nat)).getLsbD j ||
      ((0 : UInt32).toUInt64.toBitVec <<< (49 : Nat)).getLsbD j)
  have h36 : j < 36 := by omega
  have h49 : j < 49 := by omega
  simp only [BitVec.getLsbD_shiftLeft,hj,h36,h49,decide_true,Bool.not_true,Bool.and_false,Bool.false_and]

theorem compare_cut {x y : UInt64} (h : ∀ j < 32, x.toBitVec.getLsbD j = y.toBitVec.getLsbD j)
    (s : UInt64) (w : Nat) (hs : s.toNat + w ≤ 32) :
    ((x >>> s) &&& UInt64.ofNat (2 ^ w - 1)).toUInt32 =
    ((y >>> s) &&& UInt64.ofNat (2 ^ w - 1)).toUInt32 := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hw : w < 64 := by omega
  have hm : 2 ^ w - 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _)
    (Nat.pow_lt_pow_right (by decide) hw)
  have cut : (UInt64.ofNat (2 ^ w - 1)).toBitVec.getLsbD j = decide (j < w) := by
    change Nat.testBit (UInt64.ofNat (2 ^ w - 1)).toNat j = _
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hm, Nat.testBit_two_pow_sub_one]
  have sh : (s.toBitVec % 64).toNat = s.toNat := by
    change s.toNat % 64 = s.toNat
    exact Nat.mod_eq_of_lt (by omega)
  simp only [UInt64.toBitVec_toUInt32,BitVec.getLsbD_setWidth,UInt64.toBitVec_and,
    UInt64.toBitVec_shiftRight,BitVec.getLsbD_and,cut]
  change (decide (j < 32) && ((x.toBitVec >>> (s.toBitVec % 64).toNat).getLsbD j && decide (j < w))) =
    (decide (j < 32) && ((y.toBitVec >>> (s.toBitVec % 64).toNat).getLsbD j && decide (j < w)))
  rw [sh,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_ushiftRight]
  by_cases e : j < w
  · rw [h _ (by omega)]
  · simp only [e,decide_false,Bool.and_false]

theorem low_state (i t r d b du z q : UInt32) :
    let a := packSt i t r d b du z q
    let x := packSt i t r d b 0 0 0
    (a &&& 15).toUInt32 = (x &&& 15).toUInt32 ∧
    ((a >>> 4) &&& 15).toUInt32 = ((x >>> 4) &&& 15).toUInt32 ∧
    ((a >>> 8) &&& 255).toUInt32 = ((x >>> 8) &&& 255).toUInt32 ∧
    ((a >>> 16) &&& 255).toUInt32 = ((x >>> 16) &&& 255).toUInt32 ∧
    ((a >>> 24) &&& 255).toUInt32 = ((x >>> 24) &&& 255).toUInt32 := by
  have h := low_bits i t r d b du z q
  refine ⟨?_,compare_cut h 4 4 (by decide),compare_cut h 8 8 (by decide),
    compare_cut h 16 8 (by decide),compare_cut h 24 8 (by decide)⟩
  have h0 := compare_cut h 0 4 (by decide)
  simp only [UInt64.shiftRight_zero] at h0
  exact h0

theorem low_pair (x m : Int64) :
    fstI64 (packI32Pair x m) = fstI64 (packI32Pair x 0) := by
  have h : (packI32Pair x m).toUInt32 = (packI32Pair x 0).toUInt32 := by
    apply UInt32.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth, packI32Pair, UInt64.toBitVec_or,
      BitVec.getLsbD_or, UInt64.toBitVec_shiftLeft]
    change (decide (j < 32) && (x.toInt32.toUInt32.toUInt64.toBitVec.getLsbD j ||
      (m.toInt32.toUInt32.toUInt64.toBitVec <<< (32 : Nat)).getLsbD j)) =
      (decide (j < 32) && (x.toInt32.toUInt32.toUInt64.toBitVec.getLsbD j ||
      ((0 : Int64).toInt32.toUInt32.toUInt64.toBitVec <<< (32 : Nat)).getLsbD j))
    simp only [BitVec.getLsbD_shiftLeft,hj,decide_true,Bool.not_true,Bool.and_false,Bool.false_and]
  unfold fstI64
  rw [h]

theorem erased (ctx : SeedJ16Ctx) (i t r d : UInt32) (a : Int64) (b n : UInt32)
    (du z q a0 a1 a2 a3 fuel : UInt32) (m : Int64) (p : UInt64) (M : ByteArray)
    (hf : fuel > 0) (less : sndI64 p < child ctx i t r d a b n) :
    Fuse.go ctx a0 a1 a2 a3 n fuel (packSt i t r (d+n) b du z q) (packI32Pair a m) p M = M := by
  apply dead _ _ _ _ _ _ _ _ _ _ _ hf
  obtain ⟨hi,ht,hr,hd,hb⟩ := low_state i t r (d+n) b du z q
  unfold required
  rw [hi,ht,hr,hd,hb,low_pair]
  exact less

theorem ready_low (ctx : SeedJ16Ctx) (live : Bool) (i t r d : UInt32) (a : Int64) (b n : UInt32)
    {x : Int64} (hx : floorV ≤ x) (h : x < boundAt (ready ctx live i t r d a b) n) :
    x < child ctx i t r d a b n := by
  unfold ready at h
  split at h
  · unfold boundAt at h
    split at h
    · rename_i h0
      rw [beq_iff_eq.mp h0]
      exact h
    split at h
    · rename_i h1
      rw [beq_iff_eq.mp h1]
      exact h
    split at h
    · rename_i h2
      rw [beq_iff_eq.mp h2]
      exact h
    split at h
    · rename_i h3
      rw [beq_iff_eq.mp h3]
      exact h
    split at h
    · rename_i h4
      rw [beq_iff_eq.mp h4]
      exact h
    split at h
    · rename_i h5
      rw [beq_iff_eq.mp h5]
      exact h
    exact False.elim (Int64.not_lt.mpr hx h)
  · have eq : boundAt free n = floorV := by
      simp only [boundAt,free,ite_self]
    rw [eq] at h
    exact False.elim (Int64.not_lt.mpr hx h)

theorem guard_eq (ctx : SeedJ16Ctx) (live : Bool) (i t r d : UInt32) (a : Int64) (b n : UInt32)
    (du z q a0 a1 a2 a3 fuel : UInt32) (m : Int64) (p : UInt64) (M : ByteArray) :
    (if prune (ready ctx live i t r d a b) fuel p n then M else
      Fuse.go ctx a0 a1 a2 a3 n fuel (packSt i t r (d+n) b du z q) (packI32Pair a m) p M) =
      Fuse.go ctx a0 a1 a2 a3 n fuel (packSt i t r (d+n) b du z q) (packI32Pair a m) p M := by
  split
  · rename_i h
    obtain ⟨hf,low⟩ := Bool.and_eq_true_iff.mp h
    exact (erased _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (of_decide_eq_true hf)
      (ready_low _ _ _ _ _ _ _ _ _ (floor_pair p).2 (of_decide_eq_true low))).symm
  · rfl

theorem find_eq (ctx : SeedJ16Ctx) (I : UInt32) (V : Int64) (W i t r d : UInt32)
    (a : Int64) (b : UInt32) :
    find ctx (compile ctx I V W) i t r d a b = build ctx i t r d a b := by
  unfold find
  split
  · rename_i h
    simp only [compile, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,hr⟩,hd⟩ := h
    dsimp only
    split
    · simp only [compile,Array.getElem_ofFn]
      have hr' : r.toNat < 128 := UInt32.lt_iff_toNat_lt.mp hr
      have hd' : d.toNat < 90 := UInt32.lt_iff_toNat_lt.mp hd
      congr 1
      all_goals refine Eq.trans (congrArg UInt32.ofNat ?_) UInt32.ofNat_toNat
      all_goals omega
    · rfl
  · rfl

theorem go_eq (ctx : SeedJ16Ctx) (I : UInt32) (V : Int64) (W a0 a1 a2 a3 prev fuel : UInt32) :
    go ctx (compileAll ctx) (compile ctx I V W) a0 a1 a2 a3 prev fuel = Fuse.go ctx a0 a1 a2 a3 prev fuel := by
  induction fuel using WellFounded.induction (InvImage.wf UInt32.toNat Nat.lt_wfRel.wf)
    generalizing I V W a0 a1 a2 a3 prev
  rename_i fuel ih
  funext st am pMM M
  rw [Fuse.go,go]
  by_cases hf : fuel > 0
  · have hrec := ih (fuel - 1) (u32_sub_one_lt hf)
    have picked : ∀ w p q r s u, go ctx (compileAll ctx) (choose (compileAll ctx) w)
        p q r s u (fuel-1) = Fuse.go ctx p q r s u (fuel-1) := by
      intro w p q r s u
      unfold choose
      split
      · exact hrec 1 38 81 p q r s u
      split
      · exact hrec 1 39 75 p q r s u
      exact hrec 1 39 74 p q r s u
    simp only [dite_eq_left hf,picked, hrec, find_eq, build, guard_eq, PriceA.maskL_eq, PriceA.maskH_eq,
      PriceA.test_eq, PriceA.done_eq]
    rfl
  · simp only [dite_eq_right hf]

theorem part_eq (bj : BuiltJoint) : runJointPart bj = Fuse.runJointPart bj := by
  funext tp
  have ring_eq (ctx : SeedJ16Ctx) : (compileAll ctx).ring = compile ctx 0 46 89 := rfl
  simp only [runJointPart, Fuse.runJointPart, ring_eq, go_eq]

theorem search_eq : jSearch = Fuse.jSearch := by
  funext caps PRl specs R V W bm fuel gs js pa pb
  simp only [jSearch, Fuse.jSearch, part_eq]

end SuperpermLowerBounds.SeedJ16.Summit
