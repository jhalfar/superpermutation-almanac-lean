import HingePeak
import HingeReady
import PivotCaps
import Seven.Profile

namespace SuperpermLowerBounds.Seven.Ports.Hinge
open Diagram T5901
open PS (capF)

theorem peak_part {C : Scale} {caps : List (List ℕ)} {s lo hi q limit fuel ds nt a b tp : ℕ}
    (h : peak C caps s lo hi true q limit fuel ds nt a b = false)
    (l : a ≤ tp) (r : tp < b) :
    Train.Closed (PS.encB 7) (spec C caps s lo hi) true fuel (fuel-ds) nt tp := by
  simp only [peak, plan_eq] at h
  split at h
  · exact ⟨_, by assumption, .inl (launch_silent h l r)⟩
  contradiction

theorem peak_complete {caps : List (List ℕ)} {s bot hi ds nt : ℕ} (hn : 0 < nt)
    (ck : Train.limits (capF caps) s (bot+1) hi = true)
    (init : 0 ≤ previous profile ⟨capF caps,s,bot+1,hi⟩ 0 0 0)
    (hs : ∀ tp, tp < nt → Train.Closed (PS.encB 7) (spec profile caps s (bot+1) hi) true
      150 (150-ds) nt tp) : K16.FRow caps s bot hi := by
  intro hlow hprev
  apply Train.protected_levels (js:=true) (Train.limits_sound ck).1 (Train.limits_sound ck).2
    hlow hprev (tables_sound profile _ init)
  exact Train.statement (by decide) hn hs

theorem finishPeak7 {ds nt : ℕ} (hn : 0 < nt)
    (hs : ∀ tp, tp < nt → ∃ a b, a ≤ tp ∧ tp < b ∧
      peak profile Utab7 7 36 54 true 1 1000000 150 ds nt a b = false) : K16.K7 := by
  refine peak_complete (caps:=Utab7) (bot:=35) (ds:=ds) hn (by decide +kernel)
    (by decide +kernel) ?_
  intro tp ht
  obtain ⟨_,_,l,r,h⟩ := hs tp ht
  exact peak_part h l r

theorem finishPeak8 {ds nt : ℕ} (hn : 0 < nt)
    (hs : ∀ tp, tp < nt → ∃ a b, a ≤ tp ∧ tp < b ∧
      peak profile Utab8 8 36 48 true 1 1000000 150 ds nt a b = false) : K16.K8 := by
  refine peak_complete (caps:=Utab8) (bot:=35) (ds:=ds) hn (by decide +kernel)
    (by decide +kernel) ?_
  intro tp ht
  obtain ⟨_,_,l,r,h⟩ := hs tp ht
  exact peak_part h l r

end SuperpermLowerBounds.Seven.Ports.Hinge
