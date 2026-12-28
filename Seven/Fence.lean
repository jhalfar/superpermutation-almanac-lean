import Seven.Batch
import Seven.Rim

namespace SuperpermLowerBounds.Seven.Rim
open J15 J16 PS
open Classical

set_option maxHeartbeats 2400000

theorem representatives (l : List (List ℕ)) :
    ∃ k d, l.Perm (k ++ d) ∧ k.length = clsCount l ∧
      k.Pairwise (fun x y => ¬ x ~r y) := by
  induction l
  · exact ⟨[], [], .nil, by simp [clsCount], .nil⟩
  rename_i a t ih
  obtain ⟨k,d,h,he,hp⟩ := ih
  rw [clsCount_cons]
  split
  · refine ⟨k, a :: d, (h.cons a).trans ?_, by omega, hp⟩
    exact List.perm_middle.symm
  rename_i hn
  refine ⟨a :: k, d, h.cons a, by simp [he], ?_⟩
  rw [List.pairwise_cons]
  refine ⟨?_,hp⟩
  intro b hb heq
  have ht := h.mem_iff.mpr (List.mem_append_left d hb)
  exact hn ⟨b,ht,heq.symm⟩

theorem shared {Ls : List (List TRow)} {B : ℕ} (h : Sh B Ls) : KS.SharedLe Ls B := by
  unfold Sh at h
  rw [blocksR_flat] at h
  obtain ⟨k,d,p,e,u⟩ := representatives (Ls.flatMap KS.blocksT)
  have he := p.length_eq
  rw [List.length_append] at he
  exact ⟨k,d,p,by omega,u⟩

theorem toRing {L : List TRow} {l u : ℕ} {a : ℤ × ℤ}
    (h : IsPieceV 7 ((0,l,u),a) L) : KS.IsPiece .ring L ∧ K16.RIn l u L := by
  obtain ⟨ht, hz, hl, hc, hr⟩ := h.1
  exact ⟨⟨ht,hz,hl,hc⟩,hr⟩

theorem toSeq {L : List TRow} {a : ℤ × ℤ} {s : ℕ}
    (h : IsPieceV 7 ((s+1,0,0),a) L) : KS.IsPiece (.seq s) L := by
  have hw := h.1
  simp only [IsPieceW, Nat.succ_ne_zero, ite_false] at hw
  exact ⟨hw.1,hw.2.1,hw.2.2.1,Nat.le_of_succ_le_succ hw.2.2.2⟩

theorem swapShared {A B : List TRow} {m : ℕ} (h : KS.SharedLe [A,B] m) :
    KS.SharedLe [B,A] m :=
  shared (sh_swap (sh_of_sharedLe h))

theorem unite {l u : ℕ} {a : ℤ} (high : K16.T2up l u a) (low : K16.T2lo l u a) :
    K16.T2win l u := by
  intro Ls hp hS hW
  cases hp
  rename_i A As hA hAs
  cases hAs
  rename_i B Bs hB hBs
  cases hBs
  obtain ⟨hR,hI⟩ := hA
  by_cases hv : a ≤ KS.valT A
  · exact high [A,B] (.cons ⟨hR,hI,hv⟩ (.cons hB .nil)) hS hW
  have he : KS.valT A ≤ a-1 := by omega
  have hw : ([B,A].map KS.wtT).sum ≤ 89 := by
    simpa [add_comm] using hW
  have hc := low [B,A] (.cons hB (.cons ⟨hR,hI,he⟩ .nil)) (swapShared hS) hw
  simpa [add_comm] using hc

theorem prev {l u x : ℕ} (H : K16.T2win l u) (hx : l ≤ x) (hy : x ≤ u)
    (a b : ℤ × ℤ) :
    JV 7 [((0,x,x),a), ((8,0,0),b)] 46 89 1 := by
  intro Ls hp hS hW
  cases hp
  rename_i A As hA hAs
  cases hAs
  rename_i B Bs hB hBs
  cases hBs
  obtain ⟨hr, hi⟩ := toRing hA
  have hi' : K16.RIn l u A := ⟨hx.trans hi.1,hi.2.trans hy⟩
  have ht := H [A,B] (.cons ⟨hr,hi'⟩ (.cons (toSeq (s:=7) hB) .nil)) (shared hS) hW
  simpa only [List.map_cons, List.map_nil, valT_eq] using ht

theorem backward {q r : Q} {v : ℤ} {w b : ℕ} (H : JV 7 [q,r] v w b) :
    JV 7 [r,q] v w b := by
  intro Ls hp hS hW
  cases hp
  rename_i A As hA hAs
  cases hAs
  rename_i B Bs hB hBs
  cases hBs
  have ht := H [B,A] (.cons hB (.cons hA .nil)) (sh_swap hS) (by simpa [add_comm] using hW)
  simpa [add_comm] using ht

theorem leading {q r : Q} (h : 8 ≤ q.1.2.1) (hr : r.1.1 ≠ 0)
    (H : JV 7 [before q,r] 46 89 1) : Fence [q,r] 46 89 1 := by
  intro a t b he ht
  cases a
  · simp only [List.nil_append, List.cons.injEq] at he
    rw [← he.1, ← he.2]
    exact ⟨h,H⟩
  rename_i x xs
  simp only [List.cons_append, List.cons.injEq] at he
  cases xs
  · have hh := he.2
    simp only [List.nil_append, List.cons.injEq] at hh
    exact False.elim (hr (hh.1.symm ▸ ht))
  simp at he

theorem trailing {q r : Q} (h : 8 ≤ q.1.2.1) (hr : r.1.1 ≠ 0)
    (H : JV 7 [before q,r] 46 89 1) : Fence [r,q] 46 89 1 := by
  intro a t b he ht
  cases a
  · simp only [List.nil_append, List.cons.injEq] at he
    exact False.elim (hr (he.1.symm ▸ ht))
  rename_i x xs
  simp only [List.cons_append, List.cons.injEq] at he
  cases xs
  · have hh := he.2
    simp only [List.nil_append, List.cons.injEq] at hh
    rw [← he.1, ← hh.1, ← hh.2]
    exact ⟨h,backward H⟩
  simp at he

theorem seqCeiling (H : K16.TheoremK16) {L : List TRow} (hp : KS.IsPiece (.seq 7) L)
    (hw : wtK 7 L ≤ 96) : valK 7 L ≤ 39 := by
  obtain ⟨hl,_,ht,h7⟩ := hp
  have hh : holesT 7 L + 6*linksT L ≤ 96 := hw
  have hb : ∀ s ≤ 7, ∀ h ≤ 96-6*s, capF T5901.D16tab s h ≤ h+5*s+39 := by decide +kernel
  have hc := H (linksT L) (by omega) L hl ht rfl (by omega)
  have he := hb (linksT L) h7 (holesT 7 L) (by omega)
  rw [← valT_eq]
  unfold KS.valT
  omega

theorem seven {L : List TRow} (hRX : LimitedRX) (hr : KS.IsPiece .ring L)
    (hx : K16.RIn 7 7 L) : valK 7 L ≤ -1 := by
  obtain ⟨hs,hz,hl,hc⟩ := hr
  have hh := Nat.le_antisymm hx.2 hx.1
  have ht := hRX L hs hz hl hc (by omega)
  rw [hh] at ht
  change L.length ≤ 6 at ht
  rw [ring_val hz]
  omega

theorem initial (hK : K16.TheoremK16) (hRX : LimitedRX) (a b : ℤ × ℤ) :
    JV 7 [((0,7,7),a), ((8,0,0),b)] 46 89 1 := by
  intro Ls hp hS hW
  cases hp
  rename_i A As hA hAs
  cases hAs
  rename_i B Bs hB hBs
  cases hBs
  obtain ⟨hr, hi⟩ := toRing hA
  have ht := seven hRX hr hi
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hW ⊢
  have hb := seqCeiling hK (toSeq (s:=7) hB) (by omega)
  omega

theorem first (hK : K16.TheoremK16) (hRX : LimitedRX) (u : ℕ) (a b : ℤ × ℤ) :
    Fence [((0,8,u),a), ((8,0,0),b)] 46 89 1 :=
  leading le_rfl (Nat.succ_ne_zero 7) (initial hK hRX a b)

theorem later {l u : ℕ} (H : K16.T2win l u) (hl : l ≤ u) (hu : 7 ≤ u)
    (w : ℕ) (a b : ℤ × ℤ) :
    Fence [((0,u+1,w),a), ((8,0,0),b)] 46 89 1 :=
  leading (Nat.succ_le_succ hu) (Nat.succ_ne_zero 7) (prev H hl le_rfl a b)

theorem laterLast {l u : ℕ} (H : K16.T2win l u) (hl : l ≤ u) (hu : 7 ≤ u)
    (w : ℕ) (a b : ℤ × ℤ) :
    Fence [((8,0,0),b), ((0,u+1,w),a)] 46 89 1 :=
  trailing (Nat.succ_le_succ hu) (Nat.succ_ne_zero 7) (prev H hl le_rfl a b)

end SuperpermLowerBounds.Seven.Rim
