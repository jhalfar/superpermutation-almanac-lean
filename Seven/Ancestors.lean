import Seven.Frame
import Seven.RingBridge
import Seven.Common
import LowerBounds.PShapes

namespace SuperpermLowerBounds.Seven
open T5899 T5900 T5901 K16
open PS (capF SeqCapLt)

def BandOk : Prop := PS.RingCapT 7 (fun x => commonRow.getD x 0) 69

theorem band_ok (k : TheoremK16) (h : commonRing 0 127 = false) : BandOk := by
  refine PS.ringCapT_of_search (by decide) (by decide) (by decide : 0 < 127)
    (fuel:=132) (ds:=12) (M:=D16tab.getD 0 []) ?_ ?_
  · exact capWeaken (k 0 (by decide)) (by decide) (fun _ _ => le_rfl)
  · intro tp ht
    exact ⟨0,127,Nat.zero_le _,ht,h⟩

theorem band_short (h : BandOk) : LimitedRX := by
  have cmp : ∀ i, i ≤ 55 → commonRow.getD i 0 ≤ J16.RXtab.getD i 0 := by decide +kernel
  intro L hL h0 h2 hc hi
  exact le_trans (h L hL h0 h2 hc (by omega)) (cmp _ hi)

theorem band_long (k : TheoremK16) (h : BandOk) :
    PS.RingCapT 7 (fun i => TRtab.getD i 0) 84 := by
  have small : ∀ i, i ≤ 69 → commonRow.getD i 0 ≤ TRtab.getD i 0 := by decide +kernel
  have big : ∀ i, i ≤ 84 → 69 < i → capF D16tab 0 i ≤ TRtab.getD i 0 := by decide +kernel
  intro L hL h0 h2 hc hi
  by_cases a : PS.holesT 7 L ≤ 69
  · exact le_trans (h L hL h0 h2 hc a) (small _ a)
  have c := k 0 (by decide) L hL (fun x hx => by rw [h0 x hx]; omega)
    (PS.linksT_zero h0) (by omega)
  exact le_trans c (big _ hi (by omega))

theorem oldTable (k : TheoremK16) (h : BandOk) : KS.TableT :=
  ⟨precedingRows k,band_long k h⟩

theorem oldRing (k : TheoremK16) (h : BandOk) : PS.RingCapT 7 (fun i => PRtab.getD i 0) 77 := by
  have cmp : ∀ i, i ≤ 77 → min (TRtab.getD i 0) (capF D16tab 0 i) ≤ PRtab.getD i 0 := by decide +kernel
  intro L hL h0 h2 hc hi
  have ht := band_long k h L hL h0 h2 hc (by omega)
  have hc' := k 0 (by decide) L hL (fun x hx => by rw [h0 x hx]; omega) (PS.linksT_zero h0) (by omega)
  exact le_trans (le_min ht hc') (cmp _ hi)

theorem oldCaps (k : TheoremK16) (h : BandOk) : Caps := by
  have c := earlierRows k
  refine ⟨?_,?_,PS.ringCapK_of_ringCapT (oldRing k h)⟩
  · exact PS.chainCapK_of_wcap (PS.wcap_of_seqCap (c 0 (by decide)))
  · intro s hs hv
    interval_cases s
    · exact PS.pathCapK_of_seqCap (c 1 (by decide))
    · exact PS.pathCapK_of_seqCap (c 2 (by decide))
    · exact PS.pathCapK_of_seqCap (c 3 (by decide))
    · exact PS.pathCapK_of_seqCap (c 4 (by decide))
    · exact PS.pathCapK_of_seqCap (c 5 (by decide))

structure FFchecks : Prop where
  p36 : PS.profSearch 7 Mtab [(66, 36), (66, 36)] 400 0 1 0 1 = false
  p26 : PS.profSearch 7 Mtab [(50, 26), (50, 26)] 400 0 1 0 1 = false
  p34 : PS.profSearch 7 Mtab [(63, 34), (34, 16)] 400 0 1 0 1 = false
  p14 : PS.profSearch 7 Mtab [(66, 36), (31, 14)] 400 0 1 0 1 = false
  p4 : PS.profSearch 7 Mtab [(31, 14), (31, 14), (34, 16), (34, 16)] 400 0 1 0 1 = false

theorem oldProfiles (k : TheoremK16) (h : FFchecks) : Profiles := by
  have hM : PS.WCap 7 (fun x => Mtab.getD x 0) 36 :=
    PS.wcap_of_seqCap (capWeaken (earlierRows k 0 (by decide)) (by decide) (fun _ _ => le_rfl))
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact PS.noProfileK_of_search (fuel:=400) (ds:=0) (by decide) (by decide)
      (by decide : 0 < 1) hM (by decide) (by decide) (fun tp ht => ⟨0,1,Nat.zero_le _,ht,h.p36⟩)
  · exact PS.noProfileK_of_search (fuel:=400) (ds:=0) (by decide) (by decide)
      (by decide : 0 < 1) hM (by decide) (by decide) (fun tp ht => ⟨0,1,Nat.zero_le _,ht,h.p26⟩)
  · exact PS.noProfileK_of_search (fuel:=400) (ds:=0) (by decide) (by decide)
      (by decide : 0 < 1) hM (by decide) (by decide) (fun tp ht => ⟨0,1,Nat.zero_le _,ht,h.p34⟩)
  · exact PS.noProfileK_of_search (fuel:=400) (ds:=0) (by decide) (by decide)
      (by decide : 0 < 1) hM (by decide) (by decide) (fun tp ht => ⟨0,1,Nat.zero_le _,ht,h.p14⟩)
  · exact PS.noProfileK_of_search (fuel:=400) (ds:=0) (by decide) (by decide)
      (by decide : 0 < 1) hM (by decide) (by decide) (fun tp ht => ⟨0,1,Nat.zero_le _,ht,h.p4⟩)
end SuperpermLowerBounds.Seven
