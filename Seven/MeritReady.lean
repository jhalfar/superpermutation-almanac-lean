import Seven.MeritPlan
import Seven.MeritTests

namespace SuperpermLowerBounds.Seven.Paid
open T5901J T5901 PS J16 J15 Mixed
set_option maxHeartbeats 3200000

theorem readyT5 (hK : K16.TheoremK16)
    (h : Cov 91 (ranked5 [(0,9,13),(0,15,7)])) : K16.T5 := by
  have E : MeritEv [] [(4, 0, 0), (4, 0, 0), (4, 0, 0)] rT5 60 72 2 := by
    refine ⟨meritRules 3,256,[(0,9,13),(0,15,7)],true,?_,?_,?_,?_,rfl,rfl,h⟩
    · decide +kernel
    · decide
    · intro i hi
      change i+1 < 3 at hi
      have hh : i < 3 - 1 := by omega
      interval_cases i <;> rfl
    intro i hi
    change i < 3 at hi
    interval_cases i <;> decide
  have hJ : JV 7 ([(4, 0, 0), (4, 0, 0), (4, 0, 0)].zip rT5.vcl) 60 72 2 := by
    exact_mod_cast runMerit (R:=rT5) (specs:=[(4, 0, 0), (4, 0, 0), (4, 0, 0)]) (V:=60) (bm:=2) (W:=72) (PRl:=[]) hK (by
      intro q hq h0
      simp only [rT5,List.zip_cons_cons,List.zip_nil_left,List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> simp at h0) (by
      intro A q Bs e h0
      have hx : q ∈ staged [(4, 0, 0), (4, 0, 0), (4, 0, 0)] rT5 := by rw [e];simp
      simp only [staged,rT5,List.zip_cons_cons,List.zip_nil_left,List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [limit] at h0) E
  unfold K16.T5
  exact j_of_jp (fun k hk => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
      rcases hk with rfl | rfl | rfl <;> exact ⟨_, rfl⟩)
    (jp_of_jv hJ (List.Forall₂.cons (rel_seq _) (List.Forall₂.cons (rel_seq _) (List.Forall₂.cons (rel_seq _) List.Forall₂.nil))))

end SuperpermLowerBounds.Seven.Paid
