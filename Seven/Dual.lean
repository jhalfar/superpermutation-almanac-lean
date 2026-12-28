import Seven.Paid
import Seven.SplitTests

namespace SuperpermLowerBounds.Seven.Paid
open T5901J T5901 PS J16 J15 Mixed

set_option maxHeartbeats 3200000
theorem clip_at (c i : ℕ) (u : i ≤ 89) :
    (clipped c).getD i 0 = min (closedRow.getD i 0) (i+c) := by
  have e : i < 97 := by omega
  simp [clipped,List.getD, e]

theorem wholeClip (hT : KS.TableT) (hK : K16.TheoremK16) (full : J16.RX) (c : ℕ)
    (q : Q) (t : q.1.1 = 0 → q.2.2 = (c:ℤ)) :
    RingOK 7 (fun x => (clipped c).getD x 0) 89 q := by
  intro h0 L hV hH
  have a := whole hT hK full (le_refl 89) q h0 L hV hH
  have h := hV.1
  unfold IsPieceW at h
  rw [ite_eq_left h0] at h
  have u := h.2.1
  have v := (hV.2 h0).2
  rw [ring_val u,t h0] at v
  change L.length ≤ (clipped c).getD (holesT 7 L) 0
  rw [clip_at c _ hH]
  exact le_min a (by omega)

theorem splitAfter {l u w c : ℕ} (hT : KS.TableT) (hK : K16.TheoremK16)
    (full : J16.RX) (prev : K16.T2win l u) (hl : l ≤ u) (hu : 7 ≤ u)
    (hi : RimEv closedRow [(0,u+1,w),(8,0,0)] (rT2up ((c:ℤ)+1)) 46 89 1)
    (lo : RimEv (clipped c) [(8,0,0),(0,u+1,w)] (rT2lo ((c:ℤ)+1)) 46 89 1) :
    K16.T2win (u+1) w := by
  apply Rim.unite (a:=(c:ℤ)+1)
  · have j : JV 7 ([(0,u+1,w),(8,0,0)].zip (rT2up ((c:ℤ)+1)).vcl) 46 89 1 := by
      exact_mod_cast runRim (R:=rT2up ((c:ℤ)+1)) (specs:=[(0,u+1,w),(8,0,0)]) (V:=46) (bm:=1) hK (fun q _ => whole hT hK full (le_refl 89) q)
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
    exact_mod_cast runRim (R:=rT2lo ((c:ℤ)+1)) (specs:=[(8,0,0),(0,u+1,w)]) (V:=46) (bm:=1) hK (fun q hq => wholeClip hT hK full c q (small q hq))
      (Rim.laterLast prev hl hu w _ _) lo
  unfold K16.T2lo
  exact jp_of_jv j (.cons (rel_seq _) (.cons (rel_ring hK (le_refl 89)
    (fun _ _ hp _ => hp.1) (fun _ _ _ => Or.inr rfl) (fun _ _ hp => Or.inl hp.2)) .nil))

end SuperpermLowerBounds.Seven.Paid
