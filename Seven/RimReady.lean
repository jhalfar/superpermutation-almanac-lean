import Seven.Fence
import Seven.RimPlan
import Seven.RimWindows

namespace SuperpermLowerBounds.Seven.Mixed
open T5901J J16 J15

set_option maxHeartbeats 3200000

theorem nextG (h : Cov 91 (rimLow LO20j 40 20)) :
    RimEv LO20j [(8,0,0),(0,40,47)] (rT2lo 20) 46 89 1 := by
  refine ⟨lowOptions 20, 256, lowGates, true, ?_, h⟩
  decide +kernel

theorem giveG (hT : KS.TableT) (hK : K16.TheoremK16)
    (last : K16.T2win 32 39)
    (h : RimEv LO20j [(8, 0, 0), (0, 40, 47)] (rT2lo 20) 46 89 1) : K16.T2lo 40 47 20 := by
  have hJ : JV 7 ([(8, 0, 0), (0, 40, 47)].zip ((rT2lo 20)).vcl) 46 89 1 := by
    exact_mod_cast runRim hK (fun q hq => ringOK_LO hT hK (by norm_num) (a := 20) (c := 19)
        (by norm_num) lo_ge20 q
        ((by decide : ∀ q ∈ ([(8, 0, 0), (0, 40, 47)].zip ((rT2lo 20)).vcl), q.1.1 = 0 →
          q.1.2.1 = 40 ∧ q.1.2.2 = 47 ∧ q.2.2 = 20 - 1) q hq))
        (Rim.laterLast last (by decide) (by decide) 47 _ _) h
  unfold K16.T2lo
  exact jp_of_jv hJ (List.Forall₂.cons (rel_seq _) (List.Forall₂.cons (rel_ring hK (by norm_num) (fun _ _ hP _ => hP.1) (fun _ _ _ => Or.inr rfl) (fun _ _ hP => Or.inl hP.2)) List.Forall₂.nil))

theorem nextE (h : Cov 91 (rimLow LO17j 32 17)) :
    RimEv LO17j [(8,0,0),(0,32,39)] (rT2lo 17) 46 89 1 := by
  refine ⟨lowOptions 17, 256, lowGates, true, ?_, h⟩
  decide +kernel

theorem giveE (hT : KS.TableT) (hK : K16.TheoremK16)
    (last : K16.T2win 24 31)
    (h : RimEv LO17j [(8, 0, 0), (0, 32, 39)] (rT2lo 17) 46 89 1) : K16.T2lo 32 39 17 := by
  have hJ : JV 7 ([(8, 0, 0), (0, 32, 39)].zip ((rT2lo 17)).vcl) 46 89 1 := by
    exact_mod_cast runRim hK (fun q hq => ringOK_LO hT hK (by norm_num) (a := 17) (c := 16)
        (by norm_num) lo_ge17 q
        ((by decide : ∀ q ∈ ([(8, 0, 0), (0, 32, 39)].zip ((rT2lo 17)).vcl), q.1.1 = 0 →
          q.1.2.1 = 32 ∧ q.1.2.2 = 39 ∧ q.2.2 = 17 - 1) q hq))
        (Rim.laterLast last (by decide) (by decide) 39 _ _) h
  unfold K16.T2lo
  exact jp_of_jv hJ (List.Forall₂.cons (rel_seq _) (List.Forall₂.cons (rel_ring hK (by norm_num) (fun _ _ hP _ => hP.1) (fun _ _ _ => Or.inr rfl) (fun _ _ hP => Or.inl hP.2)) List.Forall₂.nil))

end SuperpermLowerBounds.Seven.Mixed
