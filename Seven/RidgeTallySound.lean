import Seven.RidgeTally
import Seven.RidgeBankSound

namespace SuperpermLowerBounds.MeritJ16.RidgeTally
open FastK16 (u32_sub_one_lt)
open Alpine (Bounds prune floorV ceilV floor_pair low_both comp_none low_state low_pair boundAt free)
set_option maxHeartbeats 3200000

theorem clipped (c : RidgeBank.Cut) (x y : Int64) (hy : floorV ≤ y)
    (low : y < threshold c) : c.keep x y = false := by
  unfold threshold at low
  dsimp only at low
  split at low
  · rename_i h
    obtain ⟨neg,ar,upper,exactly⟩ := h
    rw [Int64.lt_iff_toInt_lt,exactly] at low
    have mn := min_le_right x.toInt c.z
    have mx : max y.toInt c.z < c.cn + c.f - c.z := max_lt low upper
    simp only [RidgeBank.Cut.keep, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  · exact False.elim (Int64.not_lt.mpr hy low)

theorem extra_dead (ctx : MeritJ16Ctx) (i t r d : UInt32) (a : Int64) (b : UInt32)
    (x y : Int64) (hy : floorV ≤ y) (low : y < extra ctx i t r d a b) :
    let c := getKd ctx i
    let v := vOfFast t r d
    let w := b - (d + 6 * t)
    compOkFast ctx i a w v true = false ∧
    (k3OkFast ctx i c t r d a b w v && xrFast ctx 0 i c t r d a b x y &&
      Seven.Ridge.test 0 i t r d x y) = false ∧
    (k4OkFast ctx i c t a w v && xrFast ctx 1 i c t r d a b x y &&
      Seven.Ridge.test 1 i t r d x y) = false := by
  unfold extra at low
  dsimp only at low ⊢
  split at low
  · rename_i h
    obtain ⟨hit,early⟩ := Bool.and_eq_true_iff.mp h
    rw [Bool.not_eq_true'] at early
    obtain ⟨hl,hh⟩ := low_both low
    refine ⟨early, ?_, ?_⟩
    · split at hl
      · rw [← RidgeBank.keep_eq]
        simp only [RidgeBank.pass,hit,ite_true,clipped _ _ _ hy hl,Bool.and_false]
      · rename_i hn
        simp only [(Bool.not_eq_true _).mp hn,Bool.false_and]
    · split at hh
      · rw [← RidgeBank.keep_eq]
        simp only [RidgeBank.pass,hit,ite_true,clipped _ _ _ hy hh,Bool.and_false]
      · rename_i hn
        simp only [(Bool.not_eq_true _).mp hn,Bool.false_and]
  · exact False.elim (Int64.not_lt.mpr hy low)

theorem dead (ctx : MeritJ16Ctx) (a0 a1 a2 a3 prev fuel : UInt32) (st am p : UInt64)
    (M : ByteArray) (hf : fuel > 0) (h : sndI64 p < required ctx st am) :
    RidgeWallet.go ctx a0 a1 a2 a3 prev fuel st am p M = M := by
  unfold required fee at h
  dsimp only at h
  split at h
  · obtain ⟨done0,l,r⟩ := extra_dead _ _ _ _ _ _ _ (fstI64 p) _ (floor_pair p).2 h
    rw [RidgeWallet.go]
    simp only [dite_eq_left hf,comp_none done0,l,r,Bool.false_and,Bool.false_eq_true,ite_false,ite_self]
  · exact RidgeBank.dead _ _ _ _ _ _ _ _ _ _ _ hf h

theorem ready_low (ctx : MeritJ16Ctx) (live : Bool) (i t r d : UInt32) (a : Int64) (b n : UInt32)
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

theorem erased (ctx : MeritJ16Ctx) (i t r d : UInt32) (a : Int64) (b n : UInt32)
    (du z q a0 a1 a2 a3 fuel : UInt32) (m : Int64) (p : UInt64) (M : ByteArray)
    (hf : fuel > 0) (less : sndI64 p < child ctx i t r d a b n) :
    RidgeWallet.go ctx a0 a1 a2 a3 n fuel (packSt i t r (d+n) b du z q) (packI32Pair a m) p M = M := by
  apply dead _ _ _ _ _ _ _ _ _ _ _ hf
  obtain ⟨hi,ht,hr,hd,hb⟩ := low_state i t r (d+n) b du z q
  unfold required
  rw [hi,ht,hr,hd,hb,low_pair]
  exact less

theorem guard_eq (ctx : MeritJ16Ctx) (live : Bool) (i t r d : UInt32) (a : Int64) (b n : UInt32)
    (du z q a0 a1 a2 a3 fuel : UInt32) (m : Int64) (p : UInt64) (M : ByteArray) :
    (if prune (ready ctx live i t r d a b) fuel p n then M else
      RidgeWallet.go ctx a0 a1 a2 a3 n fuel (packSt i t r (d+n) b du z q) (packI32Pair a m) p M) =
      RidgeWallet.go ctx a0 a1 a2 a3 n fuel (packSt i t r (d+n) b du z q) (packI32Pair a m) p M := by
  split
  · rename_i h
    obtain ⟨hf,low⟩ := Bool.and_eq_true_iff.mp h
    exact (erased _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (of_decide_eq_true hf)
      (ready_low _ _ _ _ _ _ _ _ _ (floor_pair p).2 (of_decide_eq_true low))).symm
  · rfl

theorem find_eq (ctx : MeritJ16Ctx) (V : Int64) (W i t r d : UInt32) (a : Int64) (b : UInt32) :
    find ctx (compile ctx V W) i t r d a b = build ctx i t r d a b := by
  unfold find
  split
  · rename_i h
    simp only [compile, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, ht⟩, hr⟩, hd⟩ := h
    dsimp only
    split
    · simp only [compile, Array.getElem_ofFn]
      have hr' : r.toNat < 96 := UInt32.lt_iff_toNat_lt.mp hr
      have hd' : d.toNat < 85 := UInt32.lt_iff_toNat_lt.mp hd
      congr 1
      all_goals refine Eq.trans (congrArg UInt32.ofNat ?_) UInt32.ofNat_toNat
      all_goals omega
    · rfl
  · rfl

theorem go_eq (ctx : MeritJ16Ctx) (V : Int64) (W fuel : UInt32) :
    ∀ a0 a1 a2 a3 prev, go ctx (compile ctx V W) (Cedar.book ctx) a0 a1 a2 a3 prev fuel = RidgeWallet.go ctx a0 a1 a2 a3 prev fuel := by
  induction fuel using WellFounded.induction (InvImage.wf UInt32.toNat Nat.lt_wfRel.wf)
  rename_i fuel ih
  intro a0 a1 a2 a3 prev
  funext st am pMM M
  rw [RidgeWallet.go, go]
  split
  · rename_i hf
    have hrec := ih (fuel - 1) (u32_sub_one_lt hf)
    simp only [hrec, find_eq, build, RidgeBank.keep_eq, guard_eq, Hops.maskL_eq, Hops.maskH_eq, Hops.test_eq,
      Cedar.fetch_eq, Cedar.six]
    simp only [Hops.make, xrFast, xcFast, Bool.and_assoc]
    rfl
  · rfl

theorem part_eq (bj : BuiltJoint) :
    runJointPart bj = RidgeWallet.runJointPart bj := by
  funext tp
  simp only [runJointPart, RidgeWallet.runJointPart, go_eq]

theorem search_eq : jSearch = RidgeWallet.jSearch := by
  funext caps PRl specs R V W bm fuel gs js pa pb
  simp only [jSearch, RidgeWallet.jSearch, part_eq]

end SuperpermLowerBounds.MeritJ16.RidgeTally
