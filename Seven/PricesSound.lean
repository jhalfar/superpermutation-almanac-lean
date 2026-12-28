import Seven.Prices

namespace SuperpermLowerBounds.MeritJ16.Prices
open FastK16 (u32_sub_one_lt)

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

theorem live_eq (ctx : MeritJ16Ctx) (i t r d : UInt32) (a : Int64) (b : UInt32)
    {u m : Int64} (h : vOfFast t r d ≤ u) (le : u ≤ m) :
    liveFast ctx i t r d a b u = liveFast ctx i t r d a b m := by
  simp only [liveFast, Int64.not_lt.mpr h, Int64.not_lt.mpr (Int64.le_trans h le)]

theorem of_max {u v w : Int64} (h : max u v ≤ w) : u ≤ w ∧ v ≤ w := by
  rw [Int64.max_def] at h
  split at h
  · exact ⟨Int64.le_trans (by assumption) h, h⟩
  · rename_i hn
    exact ⟨h, Int64.le_trans ((Int64.le_total _ _).resolve_left hn) h⟩

theorem mask_eq (ctx : MeritJ16Ctx) (V : Int64) (W i t r d : UInt32) (a : Int64) (b : UInt32) (m : Int64) :
    mask ctx (compile ctx V W) i t r d a b m = computeMask ctx i t r d a b m := by
  simp only [mask, find_eq, make, beq_iff_eq]
  split
  · rename_i h
    rw [h]
  split
  · rename_i le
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
    simp only [hrec, mask_eq, find_eq, make, xrFast, xcFast, Bool.and_assoc]
  · rfl

theorem part_eq (bj : BuiltJoint) :
    runJointPart bj = MeritJ16.runJointPart bj := by
  funext tp
  simp only [runJointPart, MeritJ16.runJointPart, go_eq]

theorem search_eq : jSearch = MeritJ16.jSearch := by
  funext caps PRl specs R V W bm fuel gs js pa pb
  simp only [jSearch, MeritJ16.jSearch, part_eq]

end SuperpermLowerBounds.MeritJ16.Prices
