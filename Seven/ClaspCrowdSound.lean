import Seven.ClaspCrowdGate

namespace SuperpermLowerBounds.MeritJ16.ClaspCrowd
open ClaspSilo (compile)
open FastK16 (u32_sub_one_lt)
set_option maxHeartbeats 3200000

theorem go_eq (ctx : MeritJ16Ctx) (V : Int64) (W fuel : UInt32) :
    ∀ a0 a1 a2 a3 prev, go ctx (compile ctx V W) (Cedar.book ctx) a0 a1 a2 a3 prev fuel =
      ClaspSilo.go ctx (compile ctx V W) (Cedar.book ctx) a0 a1 a2 a3 prev fuel := by
  induction fuel using WellFounded.induction (InvImage.wf UInt32.toNat Nat.lt_wfRel.wf)
  rename_i fuel ih
  intro a0 a1 a2 a3 prev
  funext st am pMM M
  rw [go,ClaspSilo.go]
  by_cases hf : fuel > 0
  · rw [dite_eq_left hf,dite_eq_left hf]
    have hrec := ih (fuel - 1) (u32_sub_one_lt hf)
    simp (maxSteps := 120000) only [hrec,prune]
    simp (maxSteps := 120000) only [Cedar.fetch_eq,Cedar.six]
  rw [dite_eq_right hf,dite_eq_right hf]

theorem part_eq (bj : BuiltJoint) : runJointPart bj = ClaspWallet.runJointPart bj := by
  rw [← ClaspSilo.part_eq]
  funext tp
  simp only [runJointPart,ClaspSilo.runJointPart,go_eq]

theorem search_eq : jSearch = ClaspWallet.jSearch := by
  funext caps PRl specs R V W bm fuel gs js pa pb
  simp only [jSearch,ClaspWallet.jSearch,part_eq]

end SuperpermLowerBounds.MeritJ16.ClaspCrowd
