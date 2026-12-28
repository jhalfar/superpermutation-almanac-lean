import FiveJ.Budget

/- Specialization of J16Along (Jakub Halfar) for two or three interchangeable sequences.
   In particular the proof of row-by-row propagation still uses J16.not_along_of_parts. -/
namespace SuperpermLowerBounds.Seven.Balance

open J16
open S (PermW WLink DoorEq)
open PS (TRow IsSeq holesT linksT Closes SeqCapLt LinkK relabSeq)
open KS (maxLe Good phiAt potN potS fK minLe)
open J15 (valK wtK lk IsPieceW IsPieceC Cyc Sh blocksR clsCount clsCount_perm clsCount_sublist
  firstB lastB lastB_eq lastB_snoc retag flatJ blocksR_flatJ blocksR_append valK_append wtK_append
  le_maxLe forall₂_app getD_mid drop_mid piece_prefix piece_suffix rowOk_of_split link_of_split
  closes_first_last valK_single_gt Gate Early FinOk RowOk Bud vOf k3Ok k4Ok negInf sval pval bestF
  bestStep tmax kdF loF hiF gprod gateD digs earlyD IsPieceW.isSeq IsPieceW.ne_nil IsPieceW.le_one)

variable {k : ℕ}

section Along

variable {qs : List Q} {V : ℤ} {W B sm : ℕ} {P : ℕ → ℕ → ℕ} {PR : ℕ → ℕ}
  {enc : List ℕ → ℕ} {kd lo hi : ℕ → ℕ} {bestLe : ℕ → ℕ → ℤ → Bool}
  {gLe : ℕ → ℕ → ℕ → ℤ → Bool} {fLe : ℕ → ℕ → ℕ → ℕ → ℤ → Bool} {gi gr : ℕ} {R : Rules}

variable {fee mul : ℕ}

abbrev Path (k fee mul : ℕ) (qs : List Q) (P : ℕ → ℕ → ℕ) (PR : ℕ → ℕ) (enc : List ℕ → ℕ)
    (kd lo hi : ℕ → ℕ) (bestLe : ℕ → ℕ → ℤ → Bool) (gLe : ℕ → ℕ → ℕ → ℤ → Bool)
    (fLe : ℕ → ℕ → ℕ → ℕ → ℤ → Bool) (R : Rules) (GP EP : ℕ → ℕ → ℕ → Prop) :=
  JAlong k qs.length enc kd lo hi bestLe gLe fLe
    (more (k-1) fee mul qs.length kd (ceiling k fee mul P) (xrF R (k - 1) qs.length kd (BfOf k P PR qs) (RBfOf k P PR) (segF P (k - 1) R.pa R.pb R.ph)))
    (endAt (k-1) fee mul qs.length (xcF R (k - 1) qs.length kd (BfOf k P PR qs))) (fun c t r d => potF R.pa R.pb R.ph c t r d) GP EP

set_option maxHeartbeats 4000000 in
theorem path_inner (seri : ∀ i, i < qs.length → (qs.getD i dq).1.1 ≠ 0)
    (H : RunOK k qs W sm P PR kd lo hi bestLe gLe fLe R)
    {qpre : List Q} {Pre : List (List TRow)} {q : Q} {S : List TRow}
    {qpost : List Q} {Post : List (List TRow)}
    (M : MinAtV k qs V W B qpre Pre q S qpost Post)
    (hnf : NF k qs R.rp R.pa R.pb R.ph R.oi (Pre ++ S :: Post))
    (hRank : Ranked k fee mul qs.length (Pre ++ S :: Post))
    (hend : ∀ m pm pM : ℤ, (q.1.1 ≠ 0 → m < valK k S) → PotI k R.pa R.pb R.ph S pm pM →
      Path k fee mul qs P PR enc kd lo hi bestLe gLe fLe R (Gate gi gr 1 0) (Early gi gr 1 0)
        qpre.length (linksT S) S.length (holesT k S) (V - (Pre.map (valK k)).sum)
        (W - (Pre.map (wtK k)).sum) m pm pM (firstB S) (lastB S) (blocksR S) (flatJ Post)) :
    ∀ (rest u : List TRow) (m pm pM : ℤ), S = u ++ rest → u ≠ [] → (q.1.1 ≠ 0 → m < valK k S) →
      PotI k R.pa R.pb R.ph u pm pM →
      Path k fee mul qs P PR enc kd lo hi bestLe gLe fLe R (Gate gi gr 1 0) (Early gi gr 1 0)
        qpre.length (linksT u) u.length (holesT k u) (V - (Pre.map (valK k)).sum)
        (W - (Pre.map (wtK k)).sum) m pm pM (firstB S) (lastB u) (blocksR u)
        (rest ++ flatJ Post) := by
  have hk := H.hk
  obtain ⟨hsp1, hdrop, hqget, hi_lt⟩ := specs_at M.hspec
  obtain ⟨hkdi, hloi, hhii⟩ := H.hkd _ hi_lt
  have hkd' : kd qpre.length = q.1.1 := by rw [hkdi]; unfold kdF; rw [hsp1]
  have hlo' : lo qpre.length = q.1.2.1 := by rw [hloi]; unfold loF; rw [hsp1]
  have hhi' : hi qpre.length = q.1.2.2 := by rw [hhii]; unfold hiF; rw [hsp1]
  have hvlo : vloF R qpre.length = q.2.1 := by rw [(H.hR _ hi_lt).1, hqget]
  have hseqS := M.hS.1.1.isSeq
  have hsW := M.sumW
  have hsV := M.sumV
  have hqpost : ∀ q0 ∈ qpost, RingOK k PR W q0 ∧ q0.1.1 ≤ sm + 1 :=
    fun q0 hq0 => H.ringOK q0 (by rw [M.hspec]; simp [hq0])
  have hsmq : q.1.1 ≤ sm + 1 := H.hsm q (by rw [M.hspec]; simp)
  have hpostV : List.Forall₂ (IsPieceV k) qpost Post := M.hPost.imp fun _ _ h => h.1
  intro rest
  induction rest
  · intro u m pm pM hs hu hm hpi
    rw [List.append_nil] at hs
    subst hs
    rw [List.nil_append]
    exact hend m pm pM hm hpi
  rename_i x w ih
  intro u m pm pM hs hu hm hpi
  obtain ⟨kdx, Q0⟩ := x
  have hSs : IsSeq k (u ++ (kdx, Q0) :: w) := hs ▸ hseqS
  have hQ : Q0 ≠ [] := hSs.pieces_ne (kdx, Q0) (by simp)
  obtain ⟨v, R0, rfl⟩ := List.exists_cons_of_ne_nil hQ
  obtain ⟨hrow, hnew⟩ := rowOk_of_split (by omega) hSs
  have hlink := link_of_split hSs hu
  have hk1x : kdx ≤ 1 := M.hS.1.1.le_one (kdx, v :: R0) (by rw [hs]; simp)
  -- the prefix with the row added
  have e1 : (u ++ [(kdx, v :: R0)]).length = u.length + 1 := by simp
  have hh1 : holesT k [(kdx, v :: R0)] = k - 2 - R0.length := by
    simp [holesT]
    omega
  have e2 : holesT k (u ++ [(kdx, v :: R0)]) = holesT k u + (k - 2 - R0.length) := by
    rw [PS.holesT_append, hh1]
  have e3 : blocksR (u ++ [(kdx, v :: R0)]) = blocksR u ++ v :: R0 := by
    rw [blocksR_append]
    simp [blocksR]
  have e4 := lastB_snoc u kdx v R0
  have e5 : linksT (u ++ [(kdx, v :: R0)]) = linksT u + lk (kdx, v :: R0) := by
    have h := PS.linksT_append u (kdx, v :: R0) [] hu
    have h0 : linksT [(kdx, v :: R0)] = 0 := rfl
    rw [h, h0]
    rfl
  have hs' : S = (u ++ [(kdx, v :: R0)]) ++ w := by
    rw [hs]
    simp
  have hIH := ih (u ++ [(kdx, v :: R0)]) (max m (valK k u))
    (min pm (potF R.pa R.pb R.ph kdx (linksT u) u.length (holesT k u)))
    (max pM (potF R.pa R.pb R.ph kdx (linksT u) u.length (holesT k u))) hs' (by simp)
    (fun h0 => max_lt (hm h0) (M.rec_lt h0 hs hu)) (potI_snoc hpi hu (kdx, v :: R0) hk1x)
  rw [e1, e2, e3, e4, e5] at hIH
  -- the cut
  have hlenS : S.length = u.length + (w.length + 1) := by
    rw [hs]
    simp
  have hholx : holesT k ((kdx, v :: R0) :: w) = (k - 2 - R0.length) + holesT k w := by
    have h := PS.holesT_append (k := k) [(kdx, v :: R0)] w
    rw [hh1] at h
    exact h
  have hholS : holesT k S = holesT k u + holesT k ((kdx, v :: R0) :: w) := by
    rw [hs, PS.holesT_append]
  have hwtS := wtK_append (k := k) u (kdx, v :: R0) w hu
  rw [← hs] at hwtS
  have hvalS := valK_append (k := k) u (kdx, v :: R0) w hu
  rw [← hs] at hvalS
  have hwx : k - 2 - R0.length ≤ wtK k ((kdx, v :: R0) :: w) := by
    unfold wtK
    omega
  have hgate : Gate gi gr 1 0 qpre.length u.length (enc (lastB u) + 8192 * holesT k u) :=
    Or.inr (Or.inr (Nat.mod_one _))
  rw [List.cons_append]
  by_cases h0 : q.1.1 = 0
  · have hseq := seri qpre.length hi_lt
    rw [hqget] at hseq
    exact (hseq h0).elim
  · -- a sequence
    have hc0 : ¬ (q.1.1 == 0) = true := by simp [h0]
    have hw' : IsPieceW k q.1 (u ++ (kdx, v :: R0) :: w) := hs ▸ M.hS.1.1
    have hk1 := hw'.le_one (kdx, v :: R0) (by simp)
    obtain ⟨hsuf, hlkS, _⟩ := piece_suffix hw' h0 hu
    have hrest := M.rest_lt h0 hs hu
    have hb := best_boundV H.hc.seq
      (((q.1.1 - linksT u - lk (kdx, v :: R0), 0, 0), ((0 : ℤ), (0 : ℤ))) :: qpost)
      (((kdx, v :: R0) :: w) :: Post)
      (List.Forall₂.cons ⟨hsuf, fun h => absurd h (by simp; omega)⟩ hpostV)
      (by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨fun h => absurd h (by simp; omega), by simp; omega⟩
        · exact hqpost p hp')
      (W - (Pre.map (wtK k)).sum - wtK k u - (k - 1) * lk (kdx, v :: R0))
      (by simp only [List.map_cons, List.sum_cons]; omega) (by omega)
    simp only [List.map_cons, List.sum_cons] at hb
    -- Rule PREV at this cut
    have hprev : prevOn R kd qpre.length = true →
        prevOk (segF P (k - 1) R.pa R.pb R.ph) (BfOf k P PR qs qpre.length) (k - 1) R.pa R.pb
          R.ph kdx (potF R.pa R.pb R.ph 0 (linksT u) u.length (holesT k u)) pm pM
          (kd qpre.length - 1 - linksT u) (V - (Pre.map (valK k)).sum - valK k u)
          (W - (Pre.map (wtK k)).sum - wtK k u) = true := by
      intro hP
      have hgood := good_of_nf M hnf hkd' hP
      have hpost := best_boundV H.hc.seq qpost Post hpostV hqpost
        (W - (Pre.map (wtK k)).sum - wtK k u - (k - 1) * lk (kdx, v :: R0) -
          wtK k ((kdx, v :: R0) :: w)) (by omega) (by omega)
      have hlkS' : linksT S + 1 ≤ q.1.1 := by
        have hw2 := M.hS.1.1
        unfold IsPieceW at hw2
        rw [ite_eq_right h0] at hw2
        exact hw2.2.2.2
      rw [hkd']
      refine prev_cut (by omega) H.hc.seq H.hpa H.hab H.hXL (BfOf k P PR qs qpre.length) hs hu
        hseqS M.hS.1.1.le_one hlkS' hsmq hgood hpi (by omega) (by omega) ?_
      unfold BfOf
      rw [hdrop]
      have e7 : k - 2 = k - 1 - 1 := by omega
      rw [e7]
      push_cast at hvalS ⊢
      linarith
    have hsegment := pass_ok hk H.hc.seq M hRank hkd' hsmq h0 hs hu
    rcases (show kdx = 0 ∨ kdx = 1 by omega) with rfl | rfl
    · -- a link of weight 3
      have e6 : lk ((0 : ℕ), v :: R0) = 0 := rfl
      rw [e6] at hb hwtS hvalS hlkS hIH
      simp only [Nat.mul_zero, Nat.add_zero, Nat.sub_zero, Nat.cast_zero, sub_zero] at hb hwtS hvalS hlkS hIH
      have hv1 : 1 ≤ valK k u := by linarith
      unfold Path; rw [JAlong]
      refine ⟨hgate, hrow, ?_, ?_, hlink.1 rfl, hnew, ?_, hIH⟩
      · unfold k3Ok
        rw [hkd', ite_eq_right hc0, Bool.and_eq_true]
        refine ⟨decide_eq_true hv1, ?_⟩
        apply H.hg _ _ _ _ hi_lt (Nat.sub_le_of_le_add (by omega)) (by rw [hkd']; omega)
        rw [hdrop]
        have e7 : q.1.1 - 1 - linksT u + 1 = q.1.1 - linksT u := by omega
        rw [e7]
        show V - (Pre.map (valK k)).sum - valK k u ≤ bestF P PR (k - 1)
          ((q.1.1 - linksT u, 0, 0) :: qpost.map Prod.fst) (W - (Pre.map (wtK k)).sum - wtK k u)
        linarith
      · unfold more
        rw [hsegment,Bool.true_and]
        apply xr_true
        · exact hprev
        · intro hO
          obtain ⟨q', qpost', S', Post', hq1, hq2, hsorted⟩ := sorted_of_nf M hnf hO
          subst hq1 hq2
          have := ord_cut H M hsorted h0 hs hu (show (((0 : ℕ), v :: R0) : TRow).1 ≤ 1 by simp)
          rw [ite_eq_left rfl] at this
          rw [ite_eq_left rfl, hkd']
          exact this
      · show wtK k u + (k - 2 - R0.length) ≤ W - (Pre.map (wtK k)).sum
        omega
    · -- a link of weight 4
      have e6 : lk ((1 : ℕ), v :: R0) = 1 := rfl
      rw [e6] at hb hwtS hvalS hlkS hIH
      simp only [Nat.mul_one] at hb hwtS hvalS
      have e8 : ((k - 1 - 1 : ℕ) : ℤ) + 1 = ((k - 1 : ℕ) : ℤ) := by
        have : k - 1 - 1 + 1 = k - 1 := by omega
        exact_mod_cast this
      unfold Path; rw [JAlong]
      refine ⟨hgate, hrow, ?_, ?_, hlink.2 rfl, hnew, ?_, hIH⟩
      · unfold k4Ok
        rw [hkd']
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨by omega, ?_⟩, ?_⟩, ?_⟩
        · show ((k - 1 : ℕ) : ℤ) ≤ valK k u
          linarith
        · show k - 1 ≤ W - (Pre.map (wtK k)).sum - wtK k u
          omega
        · apply H.hg _ _ _ _ hi_lt
            (Nat.sub_le_of_le_add (Nat.sub_le_of_le_add (by omega))) (by rw [hkd']; omega)
          rw [hdrop]
          have e7 : q.1.1 - 2 - linksT u + 1 = q.1.1 - linksT u - 1 := by omega
          rw [e7]
          show V - (Pre.map (valK k)).sum - valK k u + ((k - 1 - 1 : ℕ) : ℤ) ≤
            bestF P PR (k - 1) ((q.1.1 - linksT u - 1, 0, 0) :: qpost.map Prod.fst)
              (W - (Pre.map (wtK k)).sum - wtK k u - (k - 1))
          linarith
      · unfold more
        rw [hsegment,Bool.true_and]
        apply xr_true
        · exact hprev
        · intro hO
          obtain ⟨q', qpost', S', Post', hq1, hq2, hsorted⟩ := sorted_of_nf M hnf hO
          subst hq1 hq2
          have := ord_cut H M hsorted h0 hs hu (show (((1 : ℕ), v :: R0) : TRow).1 ≤ 1 by simp)
          rw [ite_eq_right (by simp)] at this
          rw [ite_eq_right (by simp), hkd']
          exact this
      · show wtK k u + (k - 1) + (k - 2 - R0.length) ≤ W - (Pre.map (wtK k)).sum
        omega

set_option maxHeartbeats 4000000 in
theorem path_tail (seri : ∀ i, i < qs.length → (qs.getD i dq).1.1 ≠ 0)
    (H : RunOK k qs W sm P PR kd lo hi bestLe gLe fLe R) :
    ∀ (Post : List (List TRow)) (qpost qpre : List Q) (Pre : List (List TRow)) (q : Q)
      (S : List TRow), MinAtV k qs V W B qpre Pre q S qpost Post →
      NF k qs R.rp R.pa R.pb R.ph R.oi (Pre ++ S :: Post) →
      Ranked k fee mul qs.length (Pre ++ S :: Post) →
      ∀ m pm pM : ℤ, (q.1.1 ≠ 0 → m < valK k S) → PotI k R.pa R.pb R.ph S pm pM →
      Path k fee mul qs P PR enc kd lo hi bestLe gLe fLe R (Gate gi gr 1 0) (Early gi gr 1 0)
        qpre.length (linksT S) S.length (holesT k S) (V - (Pre.map (valK k)).sum)
        (W - (Pre.map (wtK k)).sum) m pm pM (firstB S) (lastB S) (blocksR S) (flatJ Post) := by
  have hk := H.hk
  intro Post
  induction Post
  · intro qpost qpre Pre q S M hnf hRank m pm pM hm hpi
    have hsp0 : qpost = [] := by
      have := M.hPost
      cases this
      rfl
    subst hsp0
    obtain ⟨hsp1, _, hqget, hi_lt⟩ := specs_at M.hspec
    obtain ⟨hkdi, hloi, hhii⟩ := H.hkd _ hi_lt
    have hkd' : kd qpre.length = q.1.1 := by rw [hkdi]; unfold kdF; rw [hsp1]
    have hsV := M.sumV
    simp only [List.map_nil, List.sum_nil, add_zero] at hsV
    have hnp : qpre.length + 1 = qs.length := by rw [M.hspec]; simp
    have hfl : flatJ ([] : List (List TRow)) = [] := rfl
    rw [hfl]
    unfold Path
    rw [JAlong]
    refine ⟨Or.inr (Or.inr (Nat.mod_one _)),
      J15.finOk_piece M.hS.toC hkd' (by rw [hloi]; unfold loF; rw [hsp1])
        (by rw [hhii]; unfold hiF; rw [hsp1]) hm, hnp, ?_, ?_⟩
    · show V - (Pre.map (valK k)).sum ≤ valK k S
      linarith
    · unfold endAt
      rw [close_ok M hRank,Bool.true_and]
      apply xc_true
      · intro h0
        rw [hkd'] at h0
        have hw := M.hS.1.1
        unfold IsPieceW at hw
        rw [ite_eq_left h0] at hw
        have hcl := M.hS.1.2 h0
        rw [ring_val hw.2.1] at hcl
        rw [(H.hR _ hi_lt).1, (H.hR _ hi_lt).2, hqget]
        exact hcl
      · intro hP
        exact prev_end M.hS.1.1.ne_nil (good_of_nf M hnf hkd' hP) hpi
      · intro hO
        have := (ordOn_spec hO).2
        omega
  rename_i S' Post' ih
  intro qpost qpre Pre q S M hnf hRank m pm pM hm hpi
  obtain ⟨q', qpost', rfl⟩ : ∃ q' qpost', qpost = q' :: qpost' := by
    have := M.hPost
    cases this
    exact ⟨_, _, rfl⟩
  obtain ⟨hsp1, hdrop, hqget, hi_lt⟩ := specs_at M.hspec
  obtain ⟨hkdi, hloi, hhii⟩ := H.hkd _ hi_lt
  have hkd' : kd qpre.length = q.1.1 := by rw [hkdi]; unfold kdF; rw [hsp1]
  have hsW := M.sumW
  have hsV := M.sumV
  have M' := M.next
  have hnf' : NF k qs R.rp R.pa R.pb R.ph R.oi ((Pre ++ [S]) ++ S' :: Post') := by
    have e : (Pre ++ [S]) ++ S' :: Post' = Pre ++ S :: S' :: Post' := by simp
    rw [e]
    exact hnf
  have hr' : Ranked k fee mul qs.length ((Pre ++ [S]) ++ S' :: Post') := by
    have e : (Pre ++ [S]) ++ S' :: Post' = Pre ++ S :: S' :: Post' := by simp
    rw [e]
    exact hRank
  have hS' := M'.hS
  obtain ⟨x0, S'', rfl⟩ := List.exists_cons_of_ne_nil hS'.1.1.ne_nil
  obtain ⟨kd0, Q0⟩ := x0
  have hseq' := hS'.1.1.isSeq
  have hQ0 : Q0 ≠ [] := hseq'.pieces_ne (kd0, Q0) List.mem_cons_self
  obtain ⟨v, R0, rfl⟩ := List.exists_cons_of_ne_nil hQ0
  obtain ⟨hrow, _⟩ := rowOk_of_split (by omega) (u := []) hseq'
  have hend' := ih qpost' (qpre ++ [q]) (Pre ++ [S]) q' ((kd0, v :: R0) :: S'') M' hnf' hr'
  have hm0 : q'.1.1 ≠ 0 → -((k - 1 : ℕ) : ℤ) < valK k ((kd0, v :: R0) :: S'') := by
    intro h0
    have h1 := valK_single_gt (k := k) (kd := kd0) (v := v) (by omega) hrow.1
    cases S''
    · exact h1
    rename_i y w''
    have h2 := M'.rec_lt h0 (u := [(kd0, v :: R0)]) (x := y) (w := w'') rfl (by simp)
    linarith
  have hinner := path_inner seri H M' hnf' hr' hend' S'' [(kd0, v :: R0)]
    (-((k - 1 : ℕ) : ℤ)) 0 0 rfl (by simp) hm0 (potI_one R.pa R.pb R.ph _)
  have f1 : (qpre ++ [q]).length = qpre.length + 1 := by simp
  have f2 : linksT [(kd0, v :: R0)] = 0 := rfl
  have f3 : [(kd0, v :: R0)].length = 1 := rfl
  have f4 : holesT k [(kd0, v :: R0)] = k - 2 - R0.length := by
    simp [holesT]
    omega
  have f5 : V - ((Pre ++ [S]).map (valK k)).sum
      = V - (Pre.map (valK k)).sum - valK k S := by
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    ring
  have f6 : W - ((Pre ++ [S]).map (wtK k)).sum
      = W - (Pre.map (wtK k)).sum - wtK k S := by
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    omega
  have f7 : firstB ((kd0, v :: R0) :: S'') = v := rfl
  have f8 := lastB_snoc [] kd0 v R0
  have f9 : blocksR [(kd0, v :: R0)] = v :: R0 := by simp [blocksR]
  rw [List.nil_append] at f8
  rw [f1, f2, f3, f4, f5, f6, f7, f8, f9] at hinner
  have hholx : holesT k ((kd0, v :: R0) :: S'') = (k - 2 - R0.length) + holesT k S'' := by
    have h := PS.holesT_append (k := k) [(kd0, v :: R0)] S''
    rw [f4] at h
    exact h
  simp only [List.map_cons, List.sum_cons] at hsW hsV
  have hp := best_boundV H.hc.seq (q' :: qpost') (((kd0, v :: R0) :: S'') :: Post')
    (M.hPost.imp fun _ _ h => h.1) (fun p hp => H.ringOK p (by rw [M.hspec]; simp [hp]))
    (W - (Pre.map (wtK k)).sum - wtK k S)
    (by simp only [List.map_cons, List.sum_cons]; omega) (by omega)
  simp only [List.map_cons, List.sum_cons] at hp
  show Path k fee mul qs P PR enc kd lo hi bestLe gLe fLe R (Gate gi gr 1 0) (Early gi gr 1 0)
      qpre.length (linksT S) S.length (holesT k S) (V - (Pre.map (valK k)).sum)
      (W - (Pre.map (wtK k)).sum) m pm pM (firstB S) (lastB S) (blocksR S)
      ((2, v :: R0) :: (S'' ++ flatJ Post'))
  unfold Path
  rw [JAlong]
  refine ⟨Or.inr (Or.inr (Nat.mod_one _)), hrow,
    J15.finOk_piece M.hS.toC hkd' (by rw [hloi]; unfold loF; rw [hsp1])
      (by rw [hhii]; unfold hiF; rw [hsp1]) hm, ?_, ?_, ?_, Or.inr (Or.inr (Nat.mod_one _)), ?_,
    hinner⟩
  · rw [M.hspec]
    simp only [List.length_append, List.length_cons]
    omega
  · apply H.hbest _ _ _ hi_lt (Nat.sub_le_of_le_add (by omega))
    rw [hdrop]
    show V - (Pre.map (valK k)).sum - valK k S ≤ bestF P PR (k - 1) ((q' :: qpost').map Prod.fst)
      (W - (Pre.map (wtK k)).sum - wtK k S)
    simp only [List.map_cons]
    linarith
  · unfold endAt
    rw [close_ok M hRank,Bool.true_and]
    apply xc_true
    · intro h0
      rw [hkd'] at h0
      have hw := M.hS.1.1
      unfold IsPieceW at hw
      rw [ite_eq_left h0] at hw
      have hcl := M.hS.1.2 h0
      rw [ring_val hw.2.1] at hcl
      rw [(H.hR _ hi_lt).1, (H.hR _ hi_lt).2, hqget]
      exact hcl
    · intro hP
      exact prev_end M.hS.1.1.ne_nil (good_of_nf M hnf hkd' hP) hpi
    · intro hO
      obtain ⟨q2, qpost2, S2, Post2, hq1, hq2, hsorted⟩ := sorted_of_nf M hnf hO
      have e1 := (List.cons.inj hq1)
      have e2 := (List.cons.inj hq2)
      obtain ⟨rfl, rfl⟩ := e1
      obtain ⟨rfl, rfl⟩ := e2
      exact ord_jump H M hsorted
  · show k - 2 - R0.length ≤ W - (Pre.map (wtK k)).sum - wtK k S
    have : k - 2 - R0.length ≤ wtK k ((kd0, v :: R0) :: S'') := by
      unfold wtK
      omega
    omega

end Along
end SuperpermLowerBounds.Seven.Balance
