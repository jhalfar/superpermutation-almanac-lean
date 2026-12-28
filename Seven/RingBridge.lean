import LowerBounds.J16Bridge

import Seven.RingProfile

/- The original RX proof and the statement restricted to the three
high windows. The upperRow argument specializes J16Bridge. -/
namespace SuperpermLowerBounds.Seven
open T5900

theorem fullRing (h₁ : ringAt 63 0 1 = false) (h₂ : ringAt 63 1 6 = false)
    (h₃ : ringAt 63 6 16 = false) (h₄ : ringAt 63 16 31 = false) : J16.EvRX := by
  refine ⟨130,11,31,by decide,?_⟩
  intro i hi
  by_cases a : i < 1
  · exact ⟨0,1,by omega,by omega,h₁⟩
  by_cases b : i < 6
  · exact ⟨1,6,by omega,by omega,h₂⟩
  by_cases c : i < 16
  · exact ⟨6,16,by omega,by omega,h₃⟩
  exact ⟨16,31,by omega,by omega,h₄⟩

def LimitedRX : Prop := PS.RingCapT 7 (fun x => J16.RXtab.getD x 0) 55

open J15 (IsPieceW)
open T5901J J16

theorem upperRow (hRX : LimitedRX) {W : ℕ} (q : Q) (hq : q.1.1 = 0 → q.1.2.2 ≤ 55) :
    RingOK 7 (fun x => RXRj.getD x 0) W q := by
  intro h0 L hV _
  have hw := hV.1
  unfold IsPieceW at hw
  rw [ite_eq_left h0] at hw
  obtain ⟨hL, hk0, h2, hc, _, hhi⟩ := hw
  have h55 : PS.holesT 7 L ≤ 55 := le_trans hhi (hq h0)
  exact le_trans (hRX L hL hk0 h2 hc h55) (rx_ge _ (by omega))

end SuperpermLowerBounds.Seven
