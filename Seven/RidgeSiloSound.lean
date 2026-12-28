import Seven.RidgeSilo
import Seven.RidgeRakeSound

namespace SuperpermLowerBounds.MeritJ16.RidgeSilo
open RidgeTally (build)
open FastK16 (u32_sub_one_lt)
set_option maxHeartbeats 3200000

private theorem force {α : Type} (f : Unit → α) : (Thunk.mk f).get = f () := rfl

theorem late_eq (ctx : MeritJ16Ctx) (V : Int64) (W i t r d : UInt32) (a : Int64) (b : UInt32) :
    late ctx (compile ctx V W) i t r d a b = build ctx i t r d a b := by
  unfold late
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨rfl, an⟩, _⟩, hb⟩, _⟩, hr⟩, _⟩ := h
    have hr' : r.toNat < 96 := UInt32.lt_iff_toNat_lt.mp hr
    have hb' : b.toNat < 85 := UInt32.lt_iff_toNat_lt.mp hb
    have ha : Int64.ofNat a.toInt.toNat = a := by
      change Int64.ofInt (a.toInt.toNat : Int) = a
      rw [Int.toNat_of_nonneg (show 0 ≤ a.toInt by exact Int64.le_iff_toInt_le.mp an), Int64.ofInt_toInt]
    dsimp only
    split
    · split
      · split
        · simp only [compile, group, Array.getElem_ofFn, force, UInt32.ofNat_toNat]
          congr 1
          all_goals first
            | refine Eq.trans (congrArg UInt32.ofNat ?_) UInt32.ofNat_toNat
            | refine Eq.trans (congrArg Int64.ofNat ?_) ha
          all_goals omega
        · rfl
      · rfl
    · rfl
  · rfl

theorem find_eq (ctx : MeritJ16Ctx) (V : Int64) (W i t r d : UInt32) (a : Int64) (b : UInt32) :
    find ctx (compile ctx V W) i t r d a b = build ctx i t r d a b := by
  unfold find
  split
  · exact RidgeTally.find_eq ctx V W i t r d a b
  · exact late_eq ctx V W i t r d a b

theorem go_eq (ctx : MeritJ16Ctx) (V : Int64) (W fuel : UInt32) :
    ∀ a0 a1 a2 a3 prev, go ctx (compile ctx V W) (Cedar.book ctx) a0 a1 a2 a3 prev fuel =
      RidgeRake.go ctx (RidgeTally.compile ctx V W) (Cedar.book ctx) a0 a1 a2 a3 prev fuel := by
  induction fuel using WellFounded.induction (InvImage.wf UInt32.toNat Nat.lt_wfRel.wf)
  rename_i fuel ih
  intro a0 a1 a2 a3 prev
  funext st am pMM M
  rw [go,RidgeRake.go]
  by_cases hf : fuel > 0
  · rw [dite_eq_left hf,dite_eq_left hf]
    have hrec := ih (fuel - 1) (u32_sub_one_lt hf)
    simp (maxSteps := 120000) only [hrec,find_eq,RidgeTally.find_eq]
  rw [dite_eq_right hf,dite_eq_right hf]

theorem part_eq (bj : BuiltJoint) : runJointPart bj = RidgeWallet.runJointPart bj := by
  rw [← RidgeRake.part_eq]
  funext tp
  simp only [runJointPart,RidgeRake.runJointPart,go_eq]

theorem search_eq : jSearch = RidgeWallet.jSearch := by
  funext caps PRl specs R V W bm fuel gs js pa pb
  simp only [jSearch,RidgeWallet.jSearch,part_eq]

end SuperpermLowerBounds.MeritJ16.RidgeSilo
