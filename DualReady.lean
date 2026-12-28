import DualNormal
import DualRideSound
import Reduced
import Seven.RidePlan

namespace SuperpermLowerBounds.Seven.Dual
open PS J15 J16 Mixed T5901 T5901J
open Paid (closedRow)
set_option maxHeartbeats 3200000

def check (gs : List (ℕ × ℕ × ℕ)) (a b : ℕ) : Bool :=
  SeedJ16.Orbit.jSearch D16tab closedRow (Grade.smallSpec 8 8) Grade.tripleRules
    52 82 2 256 gs true a b

def Ev (PRl : List ℕ) (specs : List (ℕ × ℕ × ℕ)) (R : Rules) (V W bm : ℕ) : Prop :=
  ∃ (opt : Rules) (fuel : ℕ) (gs : List (ℕ × ℕ × ℕ)) (js : Bool),
    Safe PRl (staged specs R) opt V W bm fuel gs ∧
    Normal (staged specs R) opt.rp opt.pa opt.pb opt.ph opt.oi (V : ℤ) W bm ∧
    EitherCov (gprod gs)
      (SeedJ16.jSearch D16tab PRl ((staged specs R).map Prod.fst) opt V W bm fuel gs js)
      (SeedJ16.Orbit.jSearch D16tab PRl ((staged specs R).map Prod.fst) opt V W bm fuel gs js)

theorem run {PRl : List ℕ} {specs : List (ℕ × ℕ × ℕ)} {R : Rules} {V W bm : ℕ}
    (hK : K16.TheoremK16)
    (hr : ∀ q ∈ specs.zip R.vcl, RingOK 7 (fun x => PRl.getD x 0) W q)
    (f : Seven.Rim.Fence (staged specs R) (V : ℤ) W bm)
    (h : Ev PRl specs R V W bm) : JV 7 (specs.zip R.vcl) (V : ℤ) W bm := by
  obtain ⟨opt, fuel, gs, js, hguard, normal, hcov⟩ := h
  obtain ⟨hne,hnp,hV,hW,hbm,hfuel,hpr,hspecs,hS,hsm_le,hR,hpa,hab,hXL,
    habh,hrp_lt,hoi_lt,hoi_ne,hoi_eq,hclip,hvlo,hvhi,hgs,hgs_len⟩ := hguard
  apply relax hK hW
  exact DualRideSound.ride_jv (js:=js) normal f hne hnp hV (by omega) hbm hfuel
    Mixed.small hpr hspecs (Nat.le_trans hS (by decide)) rfl hsm_le
    (limits hK hW hS hr) hR hpa hab hXL habh hrp_lt hoi_lt hoi_ne hoi_eq
    hclip hvlo hvhi hgs hgs_len hcov

theorem eight (hT : KS.TableT) (hK : K16.TheoremK16) (hRX : LimitedRX) (full : J16.RX)
    (cert : Seeds7.Audit) (book : Audit)
    (h : EitherCov 91 (Grade.seeds 8 8 Grade.gates) (check Grade.gates)) : Grade.Low 8 8 := by
  have E : Ev closedRow (Grade.smallSpec 8 8) Grade.tripleRules 52 82 2 :=
    ⟨Grade.tripleRules,256,Grade.gates,true,by decide +kernel,
      normalize hT hK full cert book,h⟩
  exact run (specs:=Grade.smallSpec 8 8) (R:=Grade.tripleRules) (V:=52) (W:=82) (bm:=2)
    hK (fun q _ => Paid.whole hT hK full (by norm_num) q)
    (Paid.boundary hRX _ _ _ (by decide +kernel)) E

end SuperpermLowerBounds.Seven.Dual
