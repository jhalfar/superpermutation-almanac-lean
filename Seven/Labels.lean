import Seven.Diagram
import Seven.Tables

/- The finite diagram is an over-approximation of the one-dimensional
arithmetic state. Code generation has no proof obligations here.
The checker certifies the initial states and the successor relations. -/

namespace SuperpermLowerBounds.Seven.Diagram

open PS (TRow)
open KS (fK RuleK)

def Model.cut (U : Model) := KS.cutF (fun _ _ _ => 0) U.threshold

def point (t r d : ℕ) (m M : ℤ) : Label := ⟨t,r,d,dominant m M⟩

variable {U : Model} {p q : Label} {e h : ℕ}

theorem cov (hc : covers p q = true) :
    p.t = q.t ∧ p.r = q.r ∧ p.d = q.d ∧ q.z ≤ p.z := by
  simpa only [covers, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] using hc

theorem cov_trans {r : Label} (h₁ : covers p q = true) (h₂ : covers q r = true) :
    covers p r = true := by
  obtain ⟨a,b,c,d⟩ := cov h₁
  obtain ⟨a',b',c',d'⟩ := cov h₂
  simp only [covers, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]
  exact ⟨a.trans a', b.trans b', c.trans c', d'.trans d⟩

theorem step_mono (hc : covers p q = true) :
    U.step q e ≤ U.step p e := by
  obtain ⟨a,b,c,d⟩ := cov hc
  simp only [Model.step,a,b,c]
  exact combine_mono d _

theorem can_mono (hc : covers p q = true) (hq : U.can q e = true) : U.can p e = true := by
  obtain ⟨a,b,c,d⟩ := cov hc
  simp only [Model.can,Model.num,a,b,c,Bool.and_eq_true,decide_eq_true_eq] at hq ⊢
  exact ⟨hq.1,hq.2.trans (step_mono hc)⟩

theorem child_mono (hc : covers p q = true) :
    covers (U.child p e h) (U.child q e h) = true := by
  obtain ⟨a,b,c,d⟩ := cov hc
  simp only [covers,Model.child,a,b,c,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  exact ⟨⟨⟨trivial,trivial⟩,trivial⟩,step_mono hc⟩

theorem live_mono (hc : covers p q = true) (hq : U.live q = true) : U.live p = true := by
  obtain ⟨a,b,c,_⟩ := cov hc
  simp only [Model.live,Model.num,a,b,c,Bool.or_eq_true] at hq ⊢
  exact hq.imp (fun g => g.imp_right (can_mono hc)) (can_mono hc)

variable {k t r d : ℕ} {m M : ℤ}

theorem can_of_cut (hm : m ≤ 0) (hM : 0 ≤ M)
    (hc : U.raw t r d = 4 ∨ U.raw t r d = 2+e)
    (hcut : U.cut t r d (min m (fK U.light U.heavy e t r d))
      (max M (fK U.light U.heavy e t r d)) = true) :
    U.can (point t r d m M) e = true := by
  simp only [Model.cut,KS.cutF,Bool.or_eq_true,decide_eq_true_eq,or_assoc] at hcut
  simp only [Model.can,Model.num,point,Model.step,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]
  refine ⟨hc,?_⟩
  apply decide_eq_true
  rw [← dominant_step m M _ (hm.trans hM)]
  exact (dominant_cut (min m (fK U.light U.heavy e t r d)) (max M (fK U.light U.heavy e t r d)) (U.threshold t r d) (by omega) (by omega)).1 hcut

theorem live_of_rule (hm : m ≤ 0) (hM : 0 ≤ M) {rest : List TRow}
    (hr : RuleK k U.raw U.light U.heavy U.cut t r d m M rest) :
    U.live (point t r d m M) = true := by
  cases rest
  · simp only [RuleK] at hr
    simp [Model.live,Model.num,point,hr]
  · rename_i Q rest
    rcases Q with ⟨e,Q⟩
    simp only [RuleK] at hr
    have c := can_of_cut hm hM hr.2.1 hr.2.2.1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr.1 with h|h <;> subst e <;> simp [Model.live,c]

theorem child_eq (U : Model) (hm : m ≤ 0) (hM : 0 ≤ M) :
    U.child (point t r d m M) e h =
    point (t+e) (r+1) (d+h) (min m (fK U.light U.heavy e t r d))
      (max M (fK U.light U.heavy e t r d)) := by
  simp only [Model.child,Model.step,point,dominant_step _ _ _ (show m ≤ M by omega)]
  rfl

variable {G : Machine} {kb i : ℕ}

theorem checkAll_get {f : ℕ → Bool} {n : ℕ} (h : checkAll f n = true) (hi : i < n) :
    f i = true := by
  induction n
  · omega
  · rename_i n ih
    rw [checkAll,Bool.and_eq_true] at h
    by_cases h' : i = n
    · exact h' ▸ h.1
    exact ih h.2 (by omega)

theorem start (hv : valid G U kb = true) (hh : h < kb) :
    G.coversAt h (initial h) = true := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true,List.mem_range] at hv
  exact hv.1.2 h hh

theorem entry (hv : valid G U kb = true) (hp : G.coversAt i p = true) :
    entryTest G U kb i = true := by
  simp only [valid,Bool.and_eq_true] at hv
  simp only [Machine.coversAt,Bool.and_eq_true,decide_eq_true_eq] at hp
  exact checkAll_get hv.2 hp.1.1

theorem label_at (hp : G.coversAt i p = true) : covers G.tags[i]! p = true := by
  exact (Bool.and_eq_true _ _).mp hp |>.2

theorem depth (hv : valid G U kb = true) (hp : G.coversAt i p = true) :
    G.code[i]!.d = p.d := by
  have h := entry hv hp
  simp only [entryTest,Bool.and_eq_true,beq_iff_eq] at h
  exact h.1.trans (cov (label_at hp)).2.2.1

theorem hit (hv : valid G U kb = true) (hp : G.coversAt i p = true) (hc : U.num p = 1) :
    G.code[i]!.bad = true := by
  have h := entry hv hp
  obtain ⟨a,b,c,_⟩ := cov (label_at hp)
  unfold Model.num at hc
  simp only [entryTest,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,Model.num,a,b,c,hc] at h
  exact h.2.resolve_right (fun k => k.1.1 rfl)

theorem action (hv : valid G U kb = true) (hp : G.coversAt i p = true)
    (hb : ¬ G.code[i]!.bad = true) (he : e ≤ 1) :
    localTest G U kb G.tags[i]! e (G.code[i]!.act e) = true := by
  have h := entry hv hp
  simp only [entryTest,Bool.and_eq_true,Bool.or_eq_true] at h
  have h' := h.2.resolve_left hb
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with rfl|rfl
  · exact h'.1.2
  · exact h'.2

theorem advance {j : ℕ} (hv : valid G U kb = true) (hp : G.coversAt i p = true)
    (hb : ¬ G.code[i]!.bad = true) (he : e ≤ 1) (hj : j < kb)
    (hc : U.can p e = true) (hl : U.live (U.child p e (kb-1-j)) = true) :
    let a := G.code[i]!.act e
    (a.mask / 2^j) % 2 = 1 ∧ G.coversAt a.dest[kb-1-j]! (U.child p e (kb-1-j)) = true := by
  have h := action hv hp hb he
  have ha := label_at hp
  have hcan := can_mono ha hc
  simp only [localTest,hcan,Bool.not_true,Bool.false_or,List.all_eq_true,List.mem_range] at h
  specialize h j hj
  have hb' := child_mono (U:=U) (e:=e) (h:=kb-1-j) ha
  have hl' := live_mono hb' hl
  simp only [hl',Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq,
    Machine.coversAt] at h
  refine ⟨h.1.1,?_⟩
  simp only [Machine.coversAt,Bool.and_eq_true]
  exact ⟨h.2.1,cov_trans h.2.2 hb'⟩

end SuperpermLowerBounds.Seven.Diagram
