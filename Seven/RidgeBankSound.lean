import Seven.RidgeBank
import LowerBounds.KRules
import Seven.AlpineSound

namespace SuperpermLowerBounds.MeritJ16.RidgeBank
open FastK16 (u32_sub_one_lt)
open Alpine (Bounds ready prune required floor_pair fee_dead comp_none child low_state low_pair ready_low)
set_option maxHeartbeats 3200000

theorem keep_eq (e : Nat) (i t r d : UInt32) (pm pM : Int64) :
    pass (charge e i t r d) i pm pM = Seven.Ridge.test e i t r d pm pM := by
  unfold pass charge Seven.Ridge.test
  split
  · simp only [credit, nx, seg, KS.look2_tab2, forward]
    have eq : supply = Seven.Ridge.supply Seven.Pocket.cap Seven.Pocket.allowance := by
      funext a b
      simp only [supply, nx, KS.look2_tab2]
      rfl
    rw [eq]
    cases e <;> rfl
  · rfl

theorem dead (ctx : MeritJ16Ctx) (a0 a1 a2 a3 prev fuel : UInt32) (st am p : UInt64)
    (M : ByteArray) (hf : fuel > 0) (h : sndI64 p < required ctx st am) :
    RidgeWallet.go ctx a0 a1 a2 a3 prev fuel st am p M = M := by
  obtain ⟨hx,hy⟩ := floor_pair p
  unfold required at h
  obtain ⟨done0,l,r⟩ := fee_dead _ _ _ _ _ _ _ _ _ hx hy h
  rw [RidgeWallet.go]
  simp only [dite_eq_left hf,comp_none done0,l,r,Bool.false_and,Bool.false_eq_true,ite_false,ite_self]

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
    simp only [hrec, find_eq, build, keep_eq, guard_eq, Hops.maskL_eq, Hops.maskH_eq, Hops.test_eq,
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

end SuperpermLowerBounds.MeritJ16.RidgeBank
