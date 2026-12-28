import Seven.JointPlan
import LowerBounds.J16Final

/- Use the window hypotheses and piece translations of J16Final.
   FastEv admits a different splitting and choice of search order for each run. -/
namespace SuperpermLowerBounds.Seven.Mixed
open PS (TRow holesT)
open J15 (negInf)
open T5901J J16

set_option linter.unusedVariables false

theorem issue_t2i (hT : KS.TableT) (hK : K16.TheoremK16) (hRX : Seven.LimitedRX)
    (h : FastEv LO22j [(8, 0, 0), (0, 48, 55)] (rT2lo 23) 46 89 1) : K16.T2lo 48 55 23 := by
  have hJ : JV 7 ([(8, 0, 0), (0, 48, 55)].zip ((rT2lo 23)).vcl) 46 89 1 := by
    exact_mod_cast run hK (fun q hq => ringOK_LO hT hK (by norm_num) (a := 23) (c := 22)
        (by norm_num) lo_ge22 q
        ((by decide : ∀ q ∈ ([(8, 0, 0), (0, 48, 55)].zip ((rT2lo 23)).vcl), q.1.1 = 0 →
          q.1.2.1 = 48 ∧ q.1.2.2 = 55 ∧ q.2.2 = 23 - 1) q hq)) h
  unfold K16.T2lo
  exact jp_of_jv hJ (List.Forall₂.cons (rel_seq _) (List.Forall₂.cons (rel_ring hK (by norm_num) (fun _ _ hP _ => hP.1) (fun _ _ _ => Or.inr rfl) (fun _ _ hP => Or.inl hP.2)) List.Forall₂.nil))

theorem issue_t4 (hT : KS.TableT) (hK : K16.TheoremK16) (hRX : Seven.LimitedRX)
    (h : FastEv DRj [(0, 8, 77), (5, 0, 0), (5, 0, 0)] rT4 56 77 2) : K16.T4 := by
  have hJ : JV 7 ([(0, 8, 77), (5, 0, 0), (5, 0, 0)].zip (rT4).vcl) 56 77 2 := by
    exact_mod_cast run hK (fun q _ => ringOK_D hT hK (by norm_num) q) h
  unfold K16.T4
  exact jp_of_jv hJ (List.Forall₂.cons (rel_ring hK (by norm_num) (fun _ _ hP hH => ⟨hP, hH⟩) (fun _ _ _ => Or.inr rfl) (fun _ _ _ => Or.inr rfl)) (List.Forall₂.cons (rel_seq _) (List.Forall₂.cons (rel_seq _) List.Forall₂.nil)))

end SuperpermLowerBounds.Seven.Mixed
