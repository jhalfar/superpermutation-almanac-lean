import Seven.Curve

namespace SuperpermLowerBounds.Seven

open PS (TRow IsSeq holesT linksT)
open KS (phiAt hdK revA)

variable {k : ℕ}

/- Adapted from Jakub Halfar, K16Word.shift_of_not_noJS, L-0027,
   956ad6cd6eba35318166f11ba293fe2d7dee18fe, Apache 2.0.
   The final step now returns simultaneous domination for all coordinates. -/
open S (PermW WLink DoorEq doorW)
open PS (LinkK)
open K16

theorem shift_dom (hk : 5 ≤ k) {L : List TRow} (hL : IsSeq k L)
    (htag : ∀ x ∈ L, x.1 ≤ 1) (hn : ¬ NoJS k L) :
    ∃ N : List TRow, IsSeq k N ∧ (∀ x ∈ N, x.1 ≤ 1) ∧ N.length = L.length ∧
      linksT N = linksT L ∧ holesT k N = holesT k L ∧ psi N = psi L + 1 ∧
      Dom k L N := by
  unfold NoJS at hn
  push Not at hn
  obtain ⟨U, ⟨kdR, Rb⟩, ⟨kd', Q'⟩, W, rfl, hR, v, f, F, hQ', hc⟩ := hn
  simp only at hQ' hR hc
  subst hQ'
  set q := Rb.getLast hR with hq
  -- facts about the old sequence
  have hRmem : ((kdR, Rb) : TRow) ∈ U ++ (kdR, Rb) :: (kd', v :: f :: F) :: W := by simp
  have hR'mem : ((kd', v :: f :: F) : TRow) ∈ U ++ (kdR, Rb) :: (kd', v :: f :: F) :: W := by simp
  have hwR := hL.words _ hRmem
  have hwR' := hL.words _ hR'mem
  have hqp : PermW k q := hwR q (List.getLast_mem hR)
  have hvp : PermW k v := hwR' v (by simp)
  have hkd' : kd' ≤ 1 := htag _ hR'mem
  have hcl := hL.classes
  have hflat : ((U ++ (kdR, Rb) :: (kd', v :: f :: F) :: W).map Prod.snd).flatten
      = ((U.map Prod.snd).flatten ++ Rb) ++ v :: (f :: F ++ (W.map Prod.snd).flatten) := by
    simp
  rw [hflat] at hcl
  have hRpw : List.Pairwise (fun a b => ¬ a ~r b) Rb :=
    (List.pairwise_append.mp (List.pairwise_append.mp hcl).1).2.1
  have hvf : ¬ v ~r f := by
    have := (List.pairwise_cons.mp (List.pairwise_append.mp hcl).2.1).1
    exact this f (by simp)
  have hvRb : ∀ w ∈ Rb, ¬ w ~r v := by
    intro w hw
    exact (List.pairwise_append.mp hcl).2.2 w (List.mem_append_right _ hw) v List.mem_cons_self
  -- the link between the two rows and the doors
  have hlinkRR : LinkK k kd' q v := by
    have hc2 := (hL.infix ⟨U, W, by simp⟩ : IsSeq k [(kdR, Rb), (kd', v :: f :: F)]).links
    exact (List.isChain_pair.mp hc2) hR (List.cons_ne_nil _ _)
  have hdR' := hL.doors _ hR'mem
  have hdvf := List.isChain_cons_cons.mp hdR'
  have hfe : f = tau2 k v := S.door_of_link (by omega) hvp (hwR' f (by simp)) hdvf.1 hvf
  -- the first row has at most `k - 2` blocks
  have hsz := hL.size_le _ hRmem
  have hsz' := hL.size_le _ hR'mem
  simp only at hsz hsz'
  have hRlen : Rb.length + 1 ≤ k - 1 := by
    by_contra hcon
    have hlen : Rb.length = k - 1 := by omega
    have ht := tau2_getLast_row (by omega) hR hwR (hL.doors _ hRmem) hRpw hlen
    rw [← hq] at ht
    rw [ht] at hc
    exact hvRb _ (List.head_mem hR) hc.symm
  -- the new sequence
  refine ⟨U ++ (kdR, Rb ++ [tau2 k q]) :: (kd', f :: F) :: W, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx w hw
      rcases List.mem_append.mp hx with hx | hx
      · exact hL.words x (List.mem_append_left _ hx) w hw
      rcases List.mem_cons.mp hx with rfl | hx
      · rcases List.mem_append.mp hw with hw | hw
        · exact hwR w hw
        · rw [List.mem_singleton.mp hw]
          exact permW_tau2 (by omega) hqp
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hwR' w (List.mem_cons_of_mem _ hw)
      · exact hL.words x (by simp [hx]) w hw
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hL.pieces_ne x (List.mem_append_left _ hx)
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact hL.pieces_ne x (by simp [hx])
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hL.size_le x (List.mem_append_left _ hx)
      rcases List.mem_cons.mp hx with rfl | hx
      · simp only [List.length_append, List.length_singleton]
        exact hRlen
      rcases List.mem_cons.mp hx with rfl | hx
      · simp only [List.length_cons] at hsz' ⊢
        omega
      · exact hL.size_le x (by simp [hx])
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hL.doors x (List.mem_append_left _ hx)
      rcases List.mem_cons.mp hx with rfl | hx
      · refine List.IsChain.append (hL.doors _ hRmem) (List.isChain_singleton _) ?_
        intro z hz w hw
        rw [List.getLast?_eq_some_getLast hR, Option.mem_def, Option.some.injEq] at hz
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hw
        rw [← hz, ← hw]
        exact wlink2_tau2 (by omega) hqp.2.1
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hdvf.2
      · exact hL.doors x (by simp [hx])
    · refine chain_replace hL.links ?_ ?_ ?_
      · intro z hz hzx hy
        have e : ((kdR, Rb ++ [tau2 k q]) : TRow).2.head hy = Rb.head hR := by
          simp [List.head_append_of_ne_nil hR]
        rw [e]
        exact hz hzx hR
      · intro hx hy
        have e1 : ((kdR, Rb ++ [tau2 k q]) : TRow).2.getLast hx = tau2 k q := by simp
        have e2 : ((kd', f :: F) : TRow).2.head hy = tau2 k v := by simp [hfe]
        rw [e1, e2]
        exact link_tau2 hk hkd' hqp hlinkRR hc
      · intro z hz hy hzz
        have e : ((kd', f :: F) : TRow).2.getLast hy
            = ((kd', v :: f :: F) : TRow).2.getLast (List.cons_ne_nil _ _) := by
          simp [List.getLast_cons]
        rw [e]
        exact hz (List.cons_ne_nil _ _) hzz
    · have hflat' : ((U ++ (kdR, Rb ++ [tau2 k q]) :: (kd', f :: F) :: W).map Prod.snd).flatten
          = ((U.map Prod.snd).flatten ++ Rb) ++ tau2 k q :: (f :: F ++ (W.map Prod.snd).flatten) := by
        simp
      rw [hflat']
      exact pairwise_replace hcl hc.symm
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact htag x (List.mem_append_left _ hx)
    rcases List.mem_cons.mp hx with rfl | hx
    · exact htag (kdR, Rb) hRmem
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hkd'
    · exact htag x (by simp [hx])
  · simp
  · exact linksT_congr (by simp)
  · simp only [PS.holesT_append, PS.holesT_cons]
    simp only [List.length_append, List.length_cons, List.length_nil] at hsz' ⊢
    omega
  · rw [psi_append, psi_append]
    simp only [psi, List.length_cons, List.length_append, List.length_nil]
    ring
  · intro a b h
    constructor

    · intro i
      refine phiAt_le_of (by simp) (linksT_congr (by simp [List.map_take])) ?_
        (hdK_congr (by simp [List.map_drop]))
      rw [List.take_append, List.take_append, PS.holesT_append, PS.holesT_append]
      have := holes_take_pair (k := k) (R0 := (kdR, Rb)) (R1 := (kd', v :: f :: F))
        (S0 := (kdR, Rb ++ [tau2 k q])) (S1 := (kd', f :: F)) (W := W)
        (by simp only [List.length_append, List.length_singleton]; omega)
        (by simp only [List.length_append, List.length_cons, List.length_nil] at hsz' ⊢; omega)
        (i - U.length)
      omega
    · have hne1 : U ++ (kdR, Rb ++ [tau2 k q]) :: (kd', f :: F) :: W ≠ [] := by simp
      have hne2 : U ++ (kdR, Rb) :: (kd', v :: f :: F) :: W ≠ [] := by simp
      rw [KS.phiAt_end a b h hne1, KS.phiAt_end a b h hne2]
      have el : linksT (U ++ (kdR, Rb ++ [tau2 k q]) :: (kd', f :: F) :: W)
          = linksT (U ++ (kdR, Rb) :: (kd', v :: f :: F) :: W) := linksT_congr (by simp)
      have eh : holesT k (U ++ (kdR, Rb ++ [tau2 k q]) :: (kd', f :: F) :: W)
          = holesT k (U ++ (kdR, Rb) :: (kd', v :: f :: F) :: W) := by
        simp only [PS.holesT_append, PS.holesT_cons]
        simp only [List.length_append, List.length_cons, List.length_nil] at hsz' ⊢
        omega
      rw [el, eh]
      simp

end SuperpermLowerBounds.Seven
