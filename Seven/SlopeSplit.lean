import Seven.SeedsTests
import Seven.Dual
import Seven.Rings
import Seven.TripleGuard
import Seven.TripleTests
import Seven.FusePlan
import Seven.FuseScalar
import Seven.RideScalar
import Seven.SlopeFuseSound
import Seven.CyclicGate
import Seven.CyclicSound

namespace SuperpermLowerBounds.Seven.Mixed
open T5901J T5901 PS J16 J15
set_option maxHeartbeats 3200000

def SlopeEv (PRl : List ℕ) (specs : List (ℕ × ℕ × ℕ)) (R : Rules) (V W bm : ℕ) : Prop :=
  ∃ (opt : Rules) (fuel : ℕ) (gs : List (ℕ × ℕ × ℕ)) (js : Bool),
    Safe PRl (staged specs R) opt V W bm fuel gs ∧
    RingSlope.Normal (staged specs R) opt.rp opt.pa opt.pb opt.ph opt.oi (V : ℤ) W bm ∧
    ThreeCov (gprod gs)
      (ScalarJ16.jSearch D16tab PRl ((staged specs R).map Prod.fst) opt V W bm fuel gs js)
      (ScalarJ16.Ride.jSearch D16tab PRl ((staged specs R).map Prod.fst) opt V W bm fuel gs js)
      (ScalarJ16.Slope.jSearch D16tab PRl ((staged specs R).map Prod.fst) opt V W bm fuel gs js)

theorem runSlope {PRl : List ℕ} {specs : List (ℕ × ℕ × ℕ)} {R : Rules} {V W bm : ℕ}
    (hK : K16.TheoremK16)
    (hr : ∀ q ∈ specs.zip R.vcl, RingOK 7 (fun x => PRl.getD x 0) W q)
    (f : Seven.Rim.Fence (staged specs R) (V : ℤ) W bm)
    (h : SlopeEv PRl specs R V W bm) : JV 7 (specs.zip R.vcl) (V : ℤ) W bm := by
  obtain ⟨opt, fuel, gs, js, hguard, normal, hcov⟩ := h
  obtain ⟨hne,hnp,hV,hW,hbm,hfuel,hpr,hspecs,hS,hsm_le,hR,hpa,hab,hXL,
    habh,hrp_lt,hoi_lt,hoi_ne,hoi_eq,hclip,hvlo,hvhi,hgs,hgs_len⟩ := hguard
  apply relax hK hW
  exact SlopeFuseSound.fuse_jv (js:=js) normal f hne hnp hV (by omega) hbm hfuel
    small hpr hspecs (Nat.le_trans hS (by decide)) rfl hsm_le
    (limits hK hW hS hr) hR hpa hab hXL habh hrp_lt hoi_lt hoi_ne hoi_eq
    hclip hvlo hvhi hgs hgs_len hcov

end SuperpermLowerBounds.Seven.Mixed

namespace SuperpermLowerBounds.Seven.Paid
open T5901J T5901 PS J16 J15 Mixed
set_option maxHeartbeats 3200000

theorem cyclic_eq (gs : List (ℕ × ℕ × ℕ)) :
    cyclicUpper gs = ScalarJ16.Slope.jSearch D16tab closedRow
      [(0,16,23),(8,0,0)] (Djokovic.rules 10) 46 89 1 256 gs true :=
  congrArg (fun f => f D16tab closedRow [(0,16,23),(8,0,0)] (Djokovic.rules 10) 46 89 1 256 gs true)
    ScalarJ16.Cyclic.search_eq

theorem splitSlope {l u w c : ℕ} (hT : KS.TableT) (hK : K16.TheoremK16)
    (full : J16.RX) (prev : K16.T2win l u) (hl : l ≤ u) (hu : 7 ≤ u)
    (hi : SlopeEv closedRow [(0,u+1,w),(8,0,0)] (rT2up ((c:ℤ)+1)) 46 89 1)
    (lo : ScalarFuseEv (clipped c) [(8,0,0),(0,u+1,w)] (rT2lo ((c:ℤ)+1)) 46 89 1) :
    K16.T2win (u+1) w := by
  apply Rim.unite (a:=(c:ℤ)+1)
  · have j : JV 7 ([(0,u+1,w),(8,0,0)].zip (rT2up ((c:ℤ)+1)).vcl) 46 89 1 := by
      exact_mod_cast runSlope (R:=rT2up ((c:ℤ)+1)) (specs:=[(0,u+1,w),(8,0,0)]) (V:=46) (bm:=1) hK (fun q _ => whole hT hK full (le_refl 89) q)
        (Rim.later prev hl hu w _ _) hi
    unfold K16.T2up
    exact jp_of_jv j (.cons (rel_ring hK (le_refl 89) (fun _ _ hp _ => hp.1)
      (fun _ _ hp => Or.inl hp.2) (fun _ _ _ => Or.inr rfl)) (.cons (rel_seq _) .nil))
  have small : ∀ q ∈ ([(8,0,0),(0,u+1,w)].zip (rT2lo ((c:ℤ)+1)).vcl), q.1.1 = 0 → q.2.2 = (c:ℤ) := by
    intro q h
    simp only [rT2lo,List.zip_cons_cons,List.zip_nil_left,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · simp
    simp
  have j : JV 7 ([(8,0,0),(0,u+1,w)].zip (rT2lo ((c:ℤ)+1)).vcl) 46 89 1 := by
    exact_mod_cast runScalarFuse (R:=rT2lo ((c:ℤ)+1)) (specs:=[(8,0,0),(0,u+1,w)]) (V:=46) (bm:=1) hK (fun q hq => wholeClip hT hK full c q (small q hq))
      (Rim.laterLast prev hl hu w _ _) lo
  unfold K16.T2lo
  exact jp_of_jv j (.cons (rel_seq _) (.cons (rel_ring hK (le_refl 89)
    (fun _ _ hp _ => hp.1) (fun _ _ _ => Or.inr rfl) (fun _ _ hp => Or.inl hp.2)) .nil))

theorem readySlopeB (hT : KS.TableT) (hK : K16.TheoremK16) (full : J16.RX) (prev : K16.T2win 8 15)
    (hi : ThreeCov 91 (upperScalar 16 23 10 [(0,9,13),(0,15,7)]) (rideUpper 16 23 10 [(0,9,13),(0,15,7)]) (cyclicUpper [(0,9,13),(0,15,7)]))
    (lo : ThreeCov 91 (lowerScalar 16 23 10 [(0,9,13),(0,15,7)]) (rideLower 16 23 10 [(0,9,13),(0,15,7)]) (fuseLower 16 23 10 [(0,9,13),(0,15,7)])) :
    K16.T2win 16 23 := by
  rw [cyclic_eq] at hi
  apply splitSlope (c:=9) hT hK full prev (by decide) (by decide)
  · refine ⟨Djokovic.rules 10,256,[(0,9,13),(0,15,7)],true,?_,?_,hi⟩
    · decide +kernel
    exact RingSlope.normalized (q:=((0,16,23),(10,1000))) (p:=((8,0,0),(-1000,1000))) rfl 1 10 15 40 46 89 1
  refine ⟨lowOptions 10,256,[(0,9,13),(0,15,7)],true,?_,lo⟩
  decide +kernel

end SuperpermLowerBounds.Seven.Paid
