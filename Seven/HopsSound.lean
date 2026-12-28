import Seven.Hops
import Seven.PricesSound

namespace SuperpermLowerBounds.MeritJ16.Hops
open FastK16 (u32_sub_one_lt)
open Prices (of_max live_eq)

theorem find_eq (ctx : MeritJ16Ctx) (V : Int64) (W i t r d : UInt32) (a : Int64) (b : UInt32) :
    find ctx (compile ctx V W) i t r d a b = make ctx i t r d a b := by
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

theorem quiet (ctx : MeritJ16Ctx) (i r key rem : UInt32) (h : relevant ctx i r rem = false) :
    gateLoop ctx i r key rem = true := by
  induction rem using WellFounded.induction (InvImage.wf UInt32.toNat Nat.lt_wfRel.wf)
  rename_i rem ih
  rw [gateLoop]
  split
  · rename_i hpos
    rw [relevant] at h
    simp only [dite_eq_left hpos, Bool.or_eq_false_iff] at h
    simp only [h.1]
    exact ih (rem-1) (u32_sub_one_lt hpos) h.2
  · rfl

theorem test_eq (ctx : MeritJ16Ctx) (i t r d : UInt32) (a : Int64) (b q : UInt32) :
    test ctx (make ctx i t r d a b) i r q d = checkGate ctx i r q d := by
  change (if relevant ctx i r ctx.ng then checkGate ctx i r q d else true) = _
  split
  · rfl
  · rename_i h
    have hn := Bool.eq_false_iff.mpr h
    simp only [checkGate, quiet ctx i r _ _ hn, ite_self]

theorem high_eq (ctx : MeritJ16Ctx) (i t r d : UInt32) (a : Int64) (b : UInt32) (m : Int64)
    (le : Prices.topV t r d ≤ m) :
    computeMask ctx i t r d a b (Prices.topV t r d) = computeMask ctx i t r d a b m := by
  obtain ⟨h0, hh1⟩ := of_max (Int64.le_refl (Prices.topV t r d))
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

theorem maskL_eq (ctx : MeritJ16Ctx) (i t r d : UInt32) (a : Int64) (b : UInt32) (m : Int64) :
    maskL ctx (make ctx i t r d a b) i t r d a b m = computeMask ctx i t (r+1) d a b m := by
  unfold maskL
  split
  · rename_i h
    rw [← beq_iff_eq.mp h]
    rfl
  split
  · exact high_eq _ _ _ _ _ _ _ _ (by assumption)
  · rfl

theorem maskH_eq (ctx : MeritJ16Ctx) (i t r d : UInt32) (a : Int64) (b : UInt32) (m : Int64) :
    maskH ctx (make ctx i t r d a b) i t r d a b m = computeMask ctx i (t+1) (r+1) d a b m := by
  unfold maskH
  split
  · exact high_eq _ _ _ _ _ _ _ _ (by assumption)
  · rfl

theorem go_eq (ctx : MeritJ16Ctx) (V : Int64) (W fuel : UInt32) :
    go ctx (compile ctx V W) fuel = MeritJ16.go ctx fuel := by
  induction fuel using WellFounded.induction (InvImage.wf UInt32.toNat Nat.lt_wfRel.wf)
  rename_i fuel ih
  funext st am pMM M
  rw [MeritJ16.go, go]
  split
  · rename_i hf
    have hrec := ih (fuel - 1) (u32_sub_one_lt hf)
    simp only [hrec, find_eq, maskL_eq, maskH_eq, test_eq]
    simp only [make, xrFast, xcFast, Bool.and_assoc]
  · rfl

theorem part_eq (bj : BuiltJoint) :
    runJointPart bj = MeritJ16.runJointPart bj := by
  funext tp
  simp only [runJointPart, MeritJ16.runJointPart, go_eq]

theorem search_eq : jSearch = MeritJ16.jSearch := by
  funext caps PRl specs R V W bm fuel gs js pa pb
  simp only [jSearch, MeritJ16.jSearch, part_eq]

end SuperpermLowerBounds.MeritJ16.Hops
