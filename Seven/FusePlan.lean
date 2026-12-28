import Seven.RidePlan
import Seven.SeedFuseSound
import Seven.ScalarFuseSound
import Seven.RimFuseSound
import Seven.HopsSound

namespace SuperpermLowerBounds.Seven.Mixed
open T5901J T5901 PS J16 J15
set_option maxHeartbeats 3200000

def ThreeCov (N : ℕ) (old ride fuse : ℕ → ℕ → Bool) : Prop :=
  ∀ i < N, ∃ l r, l ≤ i ∧ i < r ∧ (old l r = false ∨ ride l r = false ∨ fuse l r = false)

def Tail (a : ℕ) (ride fuse : ℕ → ℕ → Bool) (skip : List ℕ := []) : Prop :=
  ∀ i, a ≤ i → i < 91 → i ∉ skip → ∃ l r, l ≤ i ∧ i < r ∧ (ride l r = false ∨ fuse l r = false)

theorem ThreeCov.finish {a : ℕ} {old ride fuse : ℕ → ℕ → Bool} (h : Cov a old)
    (tail : Tail a ride fuse) : ThreeCov 91 old ride fuse := by
  intro i hi
  by_cases ha : i < a
  · obtain ⟨l,r,lo,up,hit⟩ := h i ha
    exact ⟨l,r,lo,up,Or.inl hit⟩
  obtain ⟨l,r,lo,up,hit⟩ := tail i (Nat.le_of_not_lt ha) hi (by simp)
  exact ⟨l,r,lo,up,Or.inr hit⟩

def SeedFuseEv (PRl : List ℕ) (specs : List (ℕ × ℕ × ℕ)) (R : Rules) (V W bm : ℕ) : Prop :=
  ∃ (opt : Rules) (fuel : ℕ) (gs : List (ℕ × ℕ × ℕ)) (js : Bool),
    Safe PRl (staged specs R) opt V W bm fuel gs ∧
    Seeds7.Normal (staged specs R) opt.rp opt.pa opt.pb opt.ph opt.oi (V : ℤ) W bm ∧
    ThreeCov (gprod gs)
      (SeedJ16.jSearch D16tab PRl ((staged specs R).map Prod.fst) opt V W bm fuel gs js)
      (SeedJ16.Ride.jSearch D16tab PRl ((staged specs R).map Prod.fst) opt V W bm fuel gs js)
      (SeedJ16.Fuse.jSearch D16tab PRl ((staged specs R).map Prod.fst) opt V W bm fuel gs js)

theorem runSeedFuse {PRl : List ℕ} {specs : List (ℕ × ℕ × ℕ)} {R : Rules} {V W bm : ℕ}
    (hK : K16.TheoremK16)
    (hr : ∀ q ∈ specs.zip R.vcl, RingOK 7 (fun x => PRl.getD x 0) W q)
    (f : Seven.Rim.Fence (staged specs R) (V : ℤ) W bm)
    (h : SeedFuseEv PRl specs R V W bm) : JV 7 (specs.zip R.vcl) (V : ℤ) W bm := by
  obtain ⟨opt, fuel, gs, js, hguard, normal, hcov⟩ := h
  obtain ⟨hne,hnp,hV,hW,hbm,hfuel,hpr,hspecs,hS,hsm_le,hR,hpa,hab,hXL,
    habh,hrp_lt,hoi_lt,hoi_ne,hoi_eq,hclip,hvlo,hvhi,hgs,hgs_len⟩ := hguard
  apply relax hK hW
  exact SeedFuseSound.fuse_jv (js:=js) normal f hne hnp hV (by omega) hbm hfuel
    small hpr hspecs (Nat.le_trans hS (by decide)) rfl hsm_le
    (limits hK hW hS hr) hR hpa hab hXL habh hrp_lt hoi_lt hoi_ne hoi_eq
    hclip hvlo hvhi hgs hgs_len hcov

def ScalarFuseEv (PRl : List ℕ) (specs : List (ℕ × ℕ × ℕ)) (R : Rules) (V W bm : ℕ) : Prop :=
  ∃ (opt : Rules) (fuel : ℕ) (gs : List (ℕ × ℕ × ℕ)) (js : Bool),
    Safe PRl (staged specs R) opt V W bm fuel gs ∧
    ThreeCov (gprod gs)
      (ScalarJ16.jSearch D16tab PRl ((staged specs R).map Prod.fst) opt V W bm fuel gs js)
      (ScalarJ16.Ride.jSearch D16tab PRl ((staged specs R).map Prod.fst) opt V W bm fuel gs js)
      (ScalarJ16.Fuse.jSearch D16tab PRl ((staged specs R).map Prod.fst) opt V W bm fuel gs js)

theorem runScalarFuse {PRl : List ℕ} {specs : List (ℕ × ℕ × ℕ)} {R : Rules} {V W bm : ℕ}
    (hK : K16.TheoremK16)
    (hr : ∀ q ∈ specs.zip R.vcl, RingOK 7 (fun x => PRl.getD x 0) W q)
    (f : Seven.Rim.Fence (staged specs R) (V : ℤ) W bm)
    (h : ScalarFuseEv PRl specs R V W bm) : JV 7 (specs.zip R.vcl) (V : ℤ) W bm := by
  obtain ⟨opt, fuel, gs, js, hguard, hcov⟩ := h
  obtain ⟨hne,hnp,hV,hW,hbm,hfuel,hpr,hspecs,hS,hsm_le,hR,hpa,hab,hXL,
    habh,hrp_lt,hoi_lt,hoi_ne,hoi_eq,hclip,hvlo,hvhi,hgs,hgs_len⟩ := hguard
  apply relax hK hW
  exact ScalarFuseSound.fuse_jv (js:=js) f hne hnp hV (by omega) hbm hfuel
    small hpr hspecs (Nat.le_trans hS (by decide)) rfl hsm_le
    (limits hK hW hS hr) hR hpa hab hXL habh hrp_lt hoi_lt hoi_ne hoi_eq
    hclip hvlo hvhi hgs hgs_len hcov

def RimFuseEv (PRl : List ℕ) (specs : List (ℕ × ℕ × ℕ)) (R : Rules) (V W bm : ℕ) : Prop :=
  ∃ (opt : Rules) (fuel : ℕ) (gs : List (ℕ × ℕ × ℕ)) (js : Bool),
    Safe PRl (staged specs R) opt V W bm fuel gs ∧
    ThreeCov (gprod gs)
      (RimJ16.jSearch D16tab PRl ((staged specs R).map Prod.fst) opt V W bm fuel gs js)
      (RimJ16.Ride.jSearch D16tab PRl ((staged specs R).map Prod.fst) opt V W bm fuel gs js)
      (RimJ16.Fuse.jSearch D16tab PRl ((staged specs R).map Prod.fst) opt V W bm fuel gs js)

theorem runRimFuse {PRl : List ℕ} {specs : List (ℕ × ℕ × ℕ)} {R : Rules} {V W bm : ℕ}
    (hK : K16.TheoremK16)
    (hr : ∀ q ∈ specs.zip R.vcl, RingOK 7 (fun x => PRl.getD x 0) W q)
    (f : Seven.Rim.Fence (staged specs R) (V : ℤ) W bm)
    (h : RimFuseEv PRl specs R V W bm) : JV 7 (specs.zip R.vcl) (V : ℤ) W bm := by
  obtain ⟨opt, fuel, gs, js, hguard, hcov⟩ := h
  obtain ⟨hne,hnp,hV,hW,hbm,hfuel,hpr,hspecs,hS,hsm_le,hR,hpa,hab,hXL,
    habh,hrp_lt,hoi_lt,hoi_ne,hoi_eq,hclip,hvlo,hvhi,hgs,hgs_len⟩ := hguard
  apply relax hK hW
  exact RimFuseSound.fuse_jv (js:=js) f hne hnp hV (by omega) hbm hfuel
    small hpr hspecs (Nat.le_trans hS (by decide)) rfl hsm_le
    (limits hK hW hS hr) hR hpa hab hXL habh hrp_lt hoi_lt hoi_ne hoi_eq
    hclip hvlo hvhi hgs hgs_len hcov

end SuperpermLowerBounds.Seven.Mixed
