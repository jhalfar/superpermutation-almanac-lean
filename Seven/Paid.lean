import Seven.Fence
import Seven.RimPlan
import Seven.PaidTests

namespace SuperpermLowerBounds.Seven.Paid
open T5901J T5901 PS J16 J15

set_option maxHeartbeats 3200000
def wanted (L : List TRow) : Prop := K16.R8 L ∧ 7 ≤ KS.valT L

def Third : Prop := K16.JP wanted [.ring,.seq 5,.ring] 52 82 2
def Fourth : Prop := K16.JP wanted [.ring,.seq 4,.seq 4] 56 77 2

def r3 : Rules := ⟨[(7,1000000000),noC,(7,1000000000)],true,1,10,16,43,9⟩
def r4 : Rules := ⟨[(7,1000000000),noC,noC],false,1,10,16,43,1⟩

theorem col : ∀ d ≤ 89, (d ≤ 63 → RXtab.getD d 0 ≤ closedRow.getD d 0) ∧
    (63 < d → min (DRj.getD d 0) (capF D16tab 0 d) ≤ closedRow.getD d 0) := by
  decide +kernel

theorem whole (hT : KS.TableT) (hK : K16.TheoremK16) (hRX : J16.RX) {W : ℕ}
    (hw : W ≤ 89) (q : Q) : RingOK 7 (fun x => closedRow.getD x 0) W q := by
  intro h0 L hV hH
  have hd := ringOK_D hT hK hw q h0 L hV hH
  have hl := hV.1
  unfold IsPieceW at hl
  rw [ite_eq_left h0] at hl
  obtain ⟨hs,hz,h2,hc,_,_⟩ := hl
  obtain ⟨c1,_⟩ := ring_valid hT hK hs hz h2 hc (by omega)
  obtain ⟨u,v⟩ := col (holesT 7 L) (by omega)
  rcases le_or_gt (holesT 7 L) 63 with e|e
  · exact (hRX L hs hz h2 hc e).trans (u e)
  exact (le_min hd c1).trans (v e)

theorem no_seven (hRX : LimitedRX) {q : Q} {L : List TRow}
    (h8 : q.1.2.1 = 8) (v : 0 ≤ q.2.1) (h : IsPieceV 7 (Rim.before q) L) : False := by
  have s : IsPieceV 7 ((0,7,7),q.2) L := by simpa [Rim.before,h8] using h
  obtain ⟨hr, hi⟩ := Rim.toRing s
  have neg := Rim.seven hRX hr hi
  have pos : q.2.1 ≤ valK 7 L := (s.2 rfl).1
  omega

theorem member {qs : List Q} {ls : List (List TRow)} {q : Q}
    (h : List.Forall₂ (IsPieceV 7) qs ls) (m : q ∈ qs) : ∃ L, IsPieceV 7 q L := by
  induction h
  · simp at m
  rename_i a b l n x y ih
  rcases List.mem_cons.mp m with e|e
  · subst q
    exact ⟨_,x⟩
  exact ih e

theorem boundary (hRX : LimitedRX) {qs : List Q} (v : ℤ) (w d : ℕ)
    (every : ∀ q ∈ qs, q.1.1 = 0 → q.1.2.1 = 8 ∧ 0 ≤ q.2.1) :
    Rim.Fence qs v w d := by
  intro a q b h t
  obtain ⟨lo,p⟩ := every q (by rw [h]; simp) t
  refine ⟨by omega,?_⟩
  intro Ls hp _ _
  obtain ⟨L, hL⟩ := member (q:=Rim.before q) hp (by simp)
  exact (no_seven hRX lo p hL).elim

open Mixed

theorem issue_t4 (hT : KS.TableT) (hK : K16.TheoremK16) (hRX : Seven.LimitedRX) (full : J16.RX)
    (h : RimEv closedRow [(0, 8, 77), (5, 0, 0), (5, 0, 0)] r4 56 77 2) : Fourth := by
  have hJ : JV 7 ([(0, 8, 77), (5, 0, 0), (5, 0, 0)].zip (r4).vcl) 56 77 2 := by
    exact_mod_cast runRim hK (fun q _ => whole hT hK full (by norm_num) q)
      (boundary hRX _ _ _ (by decide +kernel)) h
  unfold Fourth
  exact jp_of_jv hJ (List.Forall₂.cons (rel_ring hK (by norm_num) (fun _ _ hP hH => ⟨hP.1, hH⟩) (fun _ _ hP => Or.inl hP.2) (fun _ _ _ => Or.inr rfl)) (List.Forall₂.cons (rel_seq _) (List.Forall₂.cons (rel_seq _) List.Forall₂.nil)))

end SuperpermLowerBounds.Seven.Paid
