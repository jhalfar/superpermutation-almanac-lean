import Seven.AdaptiveReady
import Seven.TrioFlexible
import Seven.ClaspTests
import Seven.ClaspCrowdSound
import Seven.RidgeCrowdSound
import Seven.RidgeTests

namespace SuperpermLowerBounds.Seven.Paid
open T5901J T5901 PS J16 J15 Mixed
set_option maxHeartbeats 3200000

def AdaptiveEvTrio (PRl : List ℕ) (specs : List (ℕ × ℕ × ℕ)) (R : Rules) (V W bm : ℕ) : Prop :=
  ∃ (opt : Rules) (fuel : ℕ) (gs : List (ℕ × ℕ × ℕ)) (js : Bool),
    Safe PRl (staged specs R) opt V W bm fuel gs ∧
    ((staged specs R).length = 2 ∨ (staged specs R).length = 3) ∧
    (∀ i, i+1 < (staged specs R).length → (staged specs R).getD i dq = (staged specs R).getD (i+1) dq) ∧
    (∀ i, i < (staged specs R).length → ((staged specs R).getD i dq).1.1 ≠ 0) ∧
    opt.rp = 0 ∧ opt.oi = 9 ∧
    Pocket.Ready (staged specs R) opt V W bm ∧
    Ridge.Ready (staged specs R) opt V W bm ∧
    Clasp.Ready (staged specs R) opt V W bm ∧
    WalletSound.Adaptive gs (fun ps l r =>
        MeritJ16.Wallet.jSearch D16tab PRl ((staged specs R).map Prod.fst) opt V W bm fuel ps js l r &&
        MeritJ16.RidgeWallet.jSearch D16tab PRl ((staged specs R).map Prod.fst) opt V W bm fuel ps js l r &&
        MeritJ16.ClaspWallet.jSearch D16tab PRl ((staged specs R).map Prod.fst) opt V W bm fuel ps js l r)


theorem runAdaptiveTrio {PRl : List ℕ} {specs : List (ℕ × ℕ × ℕ)} {R : Rules} {V W bm : ℕ}
    (hK : K16.TheoremK16)
    (hr : ∀ q ∈ specs.zip R.vcl, RingOK 7 (fun x => PRl.getD x 0) W q)
    (f : Seven.Rim.Fence (staged specs R) (V : ℤ) W bm)
    (h : AdaptiveEvTrio PRl specs R V W bm) : JV 7 (specs.zip R.vcl) (V : ℤ) W bm := by
  obtain ⟨opt, fuel, gs, js, hguard, count, eqp, seq, erp, eoi, allowed, strong, compat, hcov⟩ := h
  obtain ⟨hne,hnp,hV,hW,hbm,hfuel,hpr,hspecs,hS,hsm_le,hR,hpa,hab,hXL,
    habh,hrp_lt,hoi_lt,hoi_ne,hoi_eq,hclip,hvlo,hvhi,hgs,hgs_len⟩ := hguard
  apply relax hK hW
  exact TrioFlexible.triple_jv (gs:=gs) (js:=js) rfl allowed strong compat count eqp seq erp eoi f hne hnp hV (by omega) hbm hfuel
    small hpr hspecs (Nat.le_trans hS (by decide)) rfl hsm_le
    (limits hK hW hS hr) hR hpa hab hXL habh hrp_lt hoi_lt hoi_ne hoi_eq
    hclip hvlo hvhi (fun g hg => (hgs g hg).2.2.1) hcov

/-- Old gates can still close either a parent or individual children. -/
def FlexibleCoverTrio : Prop :=
  ∀ i, i < 91 →
    (saved1 i (i+1) = false ∨ ridgeParent i (i+1) = false ∨ claspParent i (i+1) = false) ∨ ∀ j, j < 19 →
      split1 (i+91*j) (i+91*j+1) = false ∨ ridge1 (i+91*j) (i+91*j+1) = false ∨ clasp1 (i+91*j) (i+91*j+1) = false

theorem flexibleCoverTrio (c : FlexibleCoverTrio) :
    WalletSound.Adaptive threeGates (fun ps l r =>
      MeritJ16.Wallet.jSearch D16tab [] Pocket.specs Pocket.rules 50 84 1 256 ps true l r &&
      MeritJ16.RidgeWallet.jSearch D16tab [] Pocket.specs Pocket.rules 50 84 1 256 ps true l r &&
      MeritJ16.ClaspWallet.jSearch D16tab [] Pocket.specs Pocket.rules 50 84 1 256 ps true l r) := by
  intro t ht
  change t < 1729 at ht
  rcases c (t%91) (by omega) with done | split
  · have m : t % 91 % 13 = t % 13 := by omega
    have d : t % 91 / 13 % 7 = t / 13 % 7 := by omega
    refine ⟨twoGates,t%91,by unfold WalletSound.Allowed; decide,?_,?_,?_⟩
    · intro i r k h
      simp only [GateL,m,d] at h ⊢
      exact ⟨h.1,h.2.1,trivial⟩
    · intro i r k h
      simp only [EarlyL,m,d] at h ⊢
      exact ⟨h.1,h.2.1,trivial⟩
    · rcases done with h | h | h
      · simp only [saved1, MeritJ16.Bank.search_eq] at h
        simp [twoGates,h]
      · simp only [ridgeParent, MeritJ16.RidgeCrowd.search_eq] at h
        simp [twoGates,h]
      · simp only [claspParent, MeritJ16.ClaspCrowd.search_eq] at h
        simp [twoGates,h]
  · refine ⟨threeGates,t,by unfold WalletSound.Allowed; decide,fun _ _ _ a => a,fun _ _ _ a => a,?_⟩
    have ok := split (t/91) (by omega)
    rw [show t%91+91*(t/91)=t by omega] at ok
    rcases ok with h | h | h
    · simp only [split1, MeritJ16.Silo.search_eq] at h
      simp [threeGates,h]
    · simp only [ridge1, MeritJ16.RidgeCrowd.search_eq] at h
      simp [threeGates,h]
    · simp only [clasp1, MeritJ16.ClaspCrowd.search_eq] at h
      simp [threeGates,h]


theorem readyAdaptiveTrio (hK : K16.TheoremK16)
    (h : FlexibleCoverTrio) : K16.T1 := by
  have upper : Pocket.Upper := by
    intro t ht L hl hx hs hd
    exact hK t (by omega) L hl hx hs (by omega)
  have E : AdaptiveEvTrio [] [(8, 0, 0), (8, 0, 0)] rT1 50 84 1 := by
    refine ⟨Pocket.rules,256,threeGates,true,?_,?_,?_,?_,rfl,rfl,Pocket.ready upper,Ridge.ready upper,Clasp.ready upper,flexibleCoverTrio h⟩
    · decide +kernel
    · decide
    · intro i hi
      change i+1 < 2 at hi
      have hh : i < 2 - 1 := by omega
      interval_cases i
      rfl
    intro i hi
    change i < 2 at hi
    interval_cases i <;> decide
  have hJ : JV 7 ([(8, 0, 0), (8, 0, 0)].zip rT1.vcl) 50 84 1 := by
    exact_mod_cast runAdaptiveTrio (R:=rT1) (specs:=[(8, 0, 0), (8, 0, 0)]) (V:=50) (bm:=1) (W:=84) (PRl:=[]) hK (by
      intro q hq h0
      simp only [rT1,List.zip_cons_cons,List.zip_nil_left,List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl <;> simp at h0) (by
      intro A q Bs e h0
      have hx : q ∈ staged [(8, 0, 0), (8, 0, 0)] rT1 := by rw [e];simp
      simp only [staged,rT1,List.zip_cons_cons,List.zip_nil_left,List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hx
      rcases hx with rfl | rfl <;> simp [limit] at h0) E
  unfold K16.T1
  exact j_of_jp (fun k hk => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
      rcases hk with rfl | rfl <;> exact ⟨_, rfl⟩)
    (jp_of_jv hJ (List.Forall₂.cons (rel_seq _) (List.Forall₂.cons (rel_seq _) List.Forall₂.nil)))

end SuperpermLowerBounds.Seven.Paid
