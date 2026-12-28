import FareGo

namespace SuperpermLowerBounds.SeedJ16.Fare
open FastK16 (u32_sub_one_lt)
set_option maxHeartbeats 3200000

theorem find_eq (ctx : SeedJ16Ctx) (I : UInt32) (V : Int64) (W i t r d : UInt32)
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
      have hr' : r.toNat < 112 := UInt32.lt_iff_toNat_lt.mp hr
      have hd' : d.toNat < 75 := UInt32.lt_iff_toNat_lt.mp hd
      congr 1
      all_goals refine Eq.trans (congrArg UInt32.ofNat ?_) UInt32.ofNat_toNat
      all_goals omega
    · rfl
  · rfl

theorem quiet (ctx : SeedJ16Ctx) (i r key rem : UInt32) (h : relevant ctx i r rem = false) :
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

theorem test_eq (ctx : SeedJ16Ctx) (i t r d : UInt32) (a : Int64) (b q : UInt32) :
    test ctx (make ctx i t r d a b) i r q d = checkGate ctx i r q d := by
  change (if relevant ctx i r ctx.ng then checkGate ctx i r q d else true) = _
  split
  · rfl
  · rename_i h
    have hn := Bool.eq_false_iff.mpr h
    simp only [checkGate,quiet ctx i r _ _ hn,ite_self]

theorem done_eq (ctx : SeedJ16Ctx) (i t r d : UInt32) (a : Int64) (b q : UInt32) :
    done ctx (make ctx i t r d a b) i r q d =
      compOkFast ctx i a (b - (d + 6*t)) (vOfFast t r d) (checkEarly ctx i r q d) := by
  simp only [done,make,compOkFast]
  cases i+1 == ctx.np <;> simp

theorem live_eq (ctx : SeedJ16Ctx) (i t r d : UInt32) (a : Int64) (b : UInt32)
    {u m : Int64} (h : vOfFast t r d ≤ u) (le : u ≤ m) :
    liveFast ctx i t r d a b u = liveFast ctx i t r d a b m := by
  simp only [liveFast, Int64.not_lt.mpr h, Int64.not_lt.mpr (Int64.le_trans h le)]

theorem of_max {u v w : Int64} (h : max u v ≤ w) : u ≤ w ∧ v ≤ w := by
  rw [Int64.max_def] at h
  split at h
  · exact ⟨Int64.le_trans (by assumption) h,h⟩
  · rename_i hn
    exact ⟨h,Int64.le_trans ((Int64.le_total _ _).resolve_left hn) h⟩

theorem high_eq (ctx : SeedJ16Ctx) (i t r d : UInt32) (a : Int64) (b : UInt32) (m : Int64)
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

theorem maskL_eq (ctx : SeedJ16Ctx) (i t r d : UInt32) (a : Int64) (b : UInt32) (m : Int64) :
    maskL ctx (make ctx i t r d a b) i t r d a b m = computeMask ctx i t (r+1) d a b m := by
  unfold maskL
  split
  · rename_i h
    rw [← beq_iff_eq.mp h]
    rfl
  split
  · exact high_eq _ _ _ _ _ _ _ _ (by assumption)
  · rfl

theorem maskH_eq (ctx : SeedJ16Ctx) (i t r d : UInt32) (a : Int64) (b : UInt32) (m : Int64) :
    maskH ctx (make ctx i t r d a b) i t r d a b m = computeMask ctx i (t+1) (r+1) d a b m := by
  unfold maskH
  split
  · exact high_eq _ _ _ _ _ _ _ _ (by assumption)
  · rfl

theorem route_eq (ctx : SeedJ16Ctx) (fuel : UInt32)
    (ih : ∀ I V W p, go ctx (compileAll ctx) (compile ctx I V W) p fuel = Orbit.go ctx p fuel)
    (i : UInt32) (a : Int64) (b p : UInt32) (st am pMM : UInt64) (M : ByteArray) :
    route ctx (compileAll ctx) fuel i a b
      (fun t => go ctx (compileAll ctx) t p fuel st am pMM) p st am pMM M =
    Orbit.go ctx p fuel st am pMM M := by
  have picked : go ctx (compileAll ctx) (choose (compileAll ctx) i a) p fuel = Orbit.go ctx p fuel := by
    unfold choose
    split
    · exact ih 1 44 74 p
    split
    · exact ih 2 36 66 p
    split
    · exact ih 2 29 56 p
    exact ih 2 33 58 p
  simp only [route,picked,ite_self]

theorem go_eq (ctx : SeedJ16Ctx) (I : UInt32) (V : Int64) (W prev fuel : UInt32) :
    go ctx (compileAll ctx) (compile ctx I V W) prev fuel = Orbit.go ctx prev fuel := by
  induction fuel using WellFounded.induction (InvImage.wf UInt32.toNat Nat.lt_wfRel.wf)
    generalizing I V W prev
  rename_i fuel ih
  funext st am pMM M
  rw [Orbit.go,go]
  split
  · rename_i hf
    have hrec := ih (fuel - 1) (u32_sub_one_lt hf)
    simp only [route_eq ctx _ hrec, hrec, find_eq, maskL_eq, maskH_eq, test_eq, done_eq]
    rfl
  · rfl

theorem part_eq (bj : BuiltJoint) : runJointPart bj = Orbit.runJointPart bj := by
  funext tp
  have ring_eq (ctx : SeedJ16Ctx) : (compileAll ctx).ring = compile ctx 1 44 74 := rfl
  simp only [runJointPart, Orbit.runJointPart, ring_eq, go_eq]

theorem search_eq : jSearch = Orbit.jSearch := by
  funext caps PRl specs R V W bm fuel gs js pa pb
  simp only [jSearch, Orbit.jSearch, part_eq]

end SuperpermLowerBounds.SeedJ16.Fare
