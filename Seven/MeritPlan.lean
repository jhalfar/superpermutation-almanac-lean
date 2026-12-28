import Seven.JointPlan
import LowerBounds.MeritJ16Sound


namespace SuperpermLowerBounds.Seven.Mixed
open T5901J T5901 PS J16 J15
set_option maxHeartbeats 3200000

def MeritEv (PRl : List ℕ) (specs : List (ℕ × ℕ × ℕ)) (R : Rules) (V W bm : ℕ) : Prop :=
  ∃ (opt : Rules) (fuel : ℕ) (gs : List (ℕ × ℕ × ℕ)) (js : Bool),
    Safe PRl (staged specs R) opt V W bm fuel gs ∧
    ((staged specs R).length = 2 ∨ (staged specs R).length = 3) ∧
    (∀ i, i+1 < (staged specs R).length → (staged specs R).getD i dq = (staged specs R).getD (i+1) dq) ∧
    (∀ i, i < (staged specs R).length → ((staged specs R).getD i dq).1.1 ≠ 0) ∧
    opt.rp = 0 ∧ opt.oi = 9 ∧
    Cov (gprod gs)
      (MeritJ16.jSearch D16tab PRl ((staged specs R).map Prod.fst) opt V W bm fuel gs js)

theorem runMerit {PRl : List ℕ} {specs : List (ℕ × ℕ × ℕ)} {R : Rules} {V W bm : ℕ}
    (hK : K16.TheoremK16)
    (hr : ∀ q ∈ specs.zip R.vcl, RingOK 7 (fun x => PRl.getD x 0) W q)
    (f : Seven.Rim.Fence (staged specs R) (V : ℤ) W bm)
    (h : MeritEv PRl specs R V W bm) : JV 7 (specs.zip R.vcl) (V : ℤ) W bm := by
  obtain ⟨opt, fuel, gs, js, hguard, count, eqp, seq, erp, eoi, hcov⟩ := h
  obtain ⟨hne,hnp,hV,hW,hbm,hfuel,hpr,hspecs,hS,hsm_le,hR,hpa,hab,hXL,
    habh,hrp_lt,hoi_lt,hoi_ne,hoi_eq,hclip,hvlo,hvhi,hgs,hgs_len⟩ := hguard
  apply relax hK hW
  exact MeritJ16Sound.jv_of_fastJ16 (js:=js) rfl count eqp seq erp eoi f hne hnp hV (by omega) hbm hfuel
    small hpr hspecs (Nat.le_trans hS (by decide)) rfl hsm_le
    (limits hK hW hS hr) hR hpa hab hXL habh hrp_lt hoi_lt hoi_ne hoi_eq
    hclip hvlo hvhi hgs hgs_len hcov

end SuperpermLowerBounds.Seven.Mixed
