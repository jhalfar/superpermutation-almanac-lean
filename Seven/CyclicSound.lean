import Seven.Cyclic
import Seven.SlopeFuse

namespace SuperpermLowerBounds.ScalarJ16.Cyclic
open FastK16 (baGetU16 u32_sub_one_lt)
set_option maxHeartbeats 3200000

theorem find_eq (ctx : ScalarJ16Ctx) (I : UInt32) (V : Int64) (W i t r d : UInt32)
    (a : Int64) (b : UInt32) :
    find ctx (compile ctx I V W) i t r d a b = make ctx i t r d a b := by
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

theorem quiet (ctx : ScalarJ16Ctx) (i r key rem : UInt32) (h : relevant ctx i r rem = false) :
    gateLoop ctx i r key rem = true := by
  induction rem using WellFounded.induction (InvImage.wf UInt32.toNat Nat.lt_wfRel.wf)
  rename_i rem ih
  rw [gateLoop]
  split
  · rename_i hpos
    rw [relevant] at h
    simp only [dite_eq_left hpos,Bool.or_eq_false_iff] at h
    simp only [h.1]
    exact ih (rem-1) (u32_sub_one_lt hpos) h.2
  · rfl

theorem test_eq (ctx : ScalarJ16Ctx) (i t r d : UInt32) (a : Int64) (b q : UInt32) :
    test ctx (make ctx i t r d a b) i r q d = checkGate ctx i r q d := by
  change (if relevant ctx i r ctx.ng then checkGate ctx i r q d else true) = _
  split
  · rfl
  · rename_i h
    have hn := Bool.eq_false_iff.mpr h
    simp only [checkGate,quiet ctx i r _ _ hn,ite_self]

theorem done_eq (ctx : ScalarJ16Ctx) (i t r d : UInt32) (a : Int64) (b q : UInt32) :
    done ctx (make ctx i t r d a b) i r q d =
      compOkFast ctx i a (b - (d + 6*t)) (vOfFast t r d) (checkEarly ctx i r q d) := by
  simp only [done,make,compOkFast]
  cases i+1 == ctx.np <;> simp

theorem live_eq (ctx : ScalarJ16Ctx) (i t r d : UInt32) (a : Int64) (b : UInt32)
    {u m : Int64} (h : vOfFast t r d ≤ u) (le : u ≤ m) :
    liveFast ctx i t r d a b u = liveFast ctx i t r d a b m := by
  simp only [liveFast, Int64.not_lt.mpr h, Int64.not_lt.mpr (Int64.le_trans h le)]

theorem of_max {u v w : Int64} (h : max u v ≤ w) : u ≤ w ∧ v ≤ w := by
  rw [Int64.max_def] at h
  split at h
  · exact ⟨Int64.le_trans (by assumption) h,h⟩
  · rename_i hn
    exact ⟨h,Int64.le_trans ((Int64.le_total _ _).resolve_left hn) h⟩

theorem high_eq (ctx : ScalarJ16Ctx) (i t r d : UInt32) (a : Int64) (b : UInt32) (m : Int64)
    (le : topV t r d ≤ m) :
    computeMask ctx i t r d a b (topV t r d) = computeMask ctx i t r d a b m := by
  obtain ⟨h0, hh1⟩ := of_max (Int64.le_refl (topV t r d))
  obtain ⟨h1, hh2⟩ := of_max hh1
  obtain ⟨h2, hh3⟩ := of_max hh2
  obtain ⟨h3, hh4⟩ := of_max hh3
  obtain ⟨h4, h5⟩ := of_max hh4
  unfold computeMask
  rw [live_eq ctx i t r _ a b h0 le,
        live_eq ctx i t r _ a b h1 le,
        live_eq ctx i t r _ a b h2 le,
        live_eq ctx i t r _ a b h3 le,
        live_eq ctx i t r _ a b h4 le,
        live_eq ctx i t r _ a b h5 le]

theorem maskL_eq (ctx : ScalarJ16Ctx) (i t r d : UInt32) (a : Int64) (b : UInt32) (m : Int64) :
    maskL ctx (make ctx i t r d a b) i t r d a b m = computeMask ctx i t (r+1) d a b m := by
  unfold maskL
  split
  · rename_i h
    rw [← beq_iff_eq.mp h]
    rfl
  split
  · exact high_eq _ _ _ _ _ _ _ _ (by assumption)
  · rfl

theorem maskH_eq (ctx : ScalarJ16Ctx) (i t r d : UInt32) (a : Int64) (b : UInt32) (m : Int64) :
    maskH ctx (make ctx i t r d a b) i t r d a b m = computeMask ctx i (t+1) (r+1) d a b m := by
  unfold maskH
  split
  · exact high_eq _ _ _ _ _ _ _ _ (by assumption)
  · rfl

def tailRows (ctx : ScalarJ16Ctx) (visit : UInt32 → UInt32 → UInt32 → ByteArray → ByteArray) (pm : UInt8) :
    Nat → UInt32 → UInt32 → UInt32 → ByteArray → ByteArray
  | 0, _ => fun _ _ M => M
  | n+1,D => leg ctx visit pm (UInt32.ofNat n) D (baGetU16 ctx.ciBA D.toUSize)
      (tailRows ctx visit pm n (baGetU16 ctx.nxtBA D.toUSize))


theorem tail_ok (ctx : ScalarJ16Ctx) (visit : UInt32 → UInt32 → UInt32 → ByteArray → ByteArray)
    (pm : UInt8) (n : Nat) (D : UInt32) (hn : n ≤ 6) :
    tailRows ctx visit pm n D = fun mk du M => walkJFast ctx visit pm (UInt32.ofNat n) mk du D M := by
  induction n generalizing D
  · funext mk du M
    rw [walkJFast]
    rfl
  rename_i n ih
  have pos : UInt32.ofNat (n+1) > 0 := by
    change 0 < (UInt32.ofNat (n+1)).toNat
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega
  have down : UInt32.ofNat (n+1) - 1 = UInt32.ofNat n := by
    rw [UInt32.ofNat_add]
    exact UInt32.add_sub_cancel _ _
  rw [tailRows,ih _ (by omega)]
  funext mk du M
  conv =>
    rhs
    rw [walkJFast,dite_eq_left pos]
  simp only [down]
  rfl

theorem six (ctx : ScalarJ16Ctx) (visit : UInt32 → UInt32 → UInt32 → ByteArray → ByteArray)
    (pm : UInt8) (mk du D : UInt32) (M : ByteArray) :
    sweep ctx visit pm (record ctx D) mk du D M = walkJFast ctx visit pm 6 mk du D M := by
  change tailRows ctx visit pm 6 D mk du M = _
  rw [tail_ok _ _ _ _ _ (by decide)]
  rfl

theorem fetch_eq (ctx : ScalarJ16Ctx) (d : UInt32) : fetch ctx (book ctx) d = record ctx d := by
  unfold fetch book
  split
  · simp only [Array.getElem_ofFn,UInt32.ofNat_toNat]
  · rfl

theorem go_eq (ctx : ScalarJ16Ctx) (lim : Seven.RingSlope.Ratio) (I : UInt32) (V : Int64) (W a0 a1 a2 a3 prev fuel : UInt32) :
    go ctx lim (book ctx) (compileAll ctx) (compile ctx I V W) a0 a1 a2 a3 prev fuel = Slope.go ctx lim a0 a1 a2 a3 prev fuel := by
  induction fuel using WellFounded.induction (InvImage.wf UInt32.toNat Nat.lt_wfRel.wf)
    generalizing lim I V W a0 a1 a2 a3 prev
  rename_i fuel ih
  funext st am pMM M
  rw [Slope.go,go]
  split
  · rename_i hf
    have hrec := ih (fuel - 1) (u32_sub_one_lt hf)
    have picked : ∀ w v l p q r s u, go ctx l (book ctx) (compileAll ctx) (choose (compileAll ctx) w v)
        p q r s u (fuel-1) = Slope.go ctx l p q r s u (fuel-1) := by
      intro w v l p q r s u
      unfold choose
      split
      · exact hrec l 1 35 73 p q r s u
      split
      · exact hrec l 1 31 71 p q r s u
      split
      · exact hrec l 1 31 69 p q r s u
      split
      · exact hrec l 1 31 67 p q r s u
      split
      · exact hrec l 1 35 71 p q r s u
      split
      · exact hrec l 1 36 69 p q r s u
      split
      · exact hrec l 1 36 68 p q r s u
      split
      · exact hrec l 1 36 67 p q r s u
      split
      · exact hrec l 1 35 67 p q r s u
      exact hrec l 1 36 66 p q r s u
    simp only [picked, hrec, find_eq, maskL_eq, maskH_eq, test_eq, done_eq,fetch_eq,six]
    rfl
  · rfl

theorem part_eq (bj : BuiltJoint) : runJointPart bj = Slope.runJointPart bj := by
  funext tp
  have ring_eq (ctx : ScalarJ16Ctx) : (compileAll ctx).ring = compile ctx 0 46 89 := rfl
  simp only [runJointPart, Slope.runJointPart, ring_eq, go_eq]

theorem search_eq : jSearch = Slope.jSearch := by
  funext caps PRl specs R V W bm fuel gs js pa pb
  simp only [jSearch, Slope.jSearch, part_eq]

end SuperpermLowerBounds.ScalarJ16.Cyclic
