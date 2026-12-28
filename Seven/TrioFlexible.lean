import Seven.Flexible
import Seven.RidgeWalletSound
import Seven.ClaspWalletSound

/- Split a selection of T1 gates by adding a digit. The projection forgets
   that digit on every branch that already has a proof. This specializes
   the final assembly to the Wallet, Ridge and Clasp evaluators. The
   original completeness argument is due to Stefan Djokovic, d8beb42a47aed0ad5d844fea90c327b85500cafa. -/
namespace SuperpermLowerBounds.TrioFlexible
open WalletSound

open MeritJ16Sound
open S (PermW WLink DoorEq)
open PS (TRow IsSeq holesT linksT Closes SeqCapLt LinkK permCodes ciTab nxtTab sdTab encB capF idcF)
open KS (tabA tab2 look2 maxLe maxLeN par Good)
open J15 (valK wtK lk IsPieceW IsPieceC Cyc Sh blocksR clsCount clsCount_perm
  firstB lastB lastB_snoc flatJ blocksR_flatJ blocksR_append valK_append wtK_append
  rowOk_of_split Gate Early FinOk RowOk Bud vOf k3Ok k4Ok negInf sval pval bestF
  bestStep kdF loF hiF gprod digs GateL EarlyL Id1 MC MB)
open J16 (Q dq IsPieceV IsPieceCV JV CEV NF Rules vloF vhiF prevOn ordOn potF segF cn1F a2pF fG
  prevOk prevEnd xrF xcF RunOK BfOf RBfOf JAlong JAlongR)
open FastK16 (baGetU8 baSetU8 baGetU16 baGetI64 packU16Arr packI64Arr u32_sub_one_lt)
open MeritJ16
open FastSound

private theorem noJSAlongJ_of_noJS_piece :
    ∀ (S : List TRow) (rest : List TRow) (last : List ℕ) (hlast_row : TRow)
      (hne : hlast_row.2 ≠ []) (heq : hlast_row.2.getLast hne = last),
      K16.NoJS 7 (hlast_row :: S) →
      (∀ x ∈ S, x.1 ≤ 1) →
      (∀ x ∈ S, x.2 ≠ []) →
      (∀ l, (∃ r ∈ S, ∃ hne' : r.2 ≠ [], r.2.getLast hne' = l) ∨ l = last → NoJSAlongJ l rest) →
      NoJSAlongJ last (S ++ rest)
  | [], rest, last, _, _, _, _, _, _, hrest => hrest last (Or.inr rfl)
  | (kd, []) :: _, _, _, _, _, _, _, _, hneS, _ => absurd rfl (hneS _ List.mem_cons_self)
  | (kd, v :: R) :: S', rest, last, hlast_row, hne, heq, hno, hle1, hneS, hrest => by
    have hkd : kd ≤ 1 := hle1 _ List.mem_cons_self
    have hstep : v ~r K16.tau2 7 last → R = [] := by
      intro hrot
      cases R with
      | nil => rfl
      | cons f F =>
        exact absurd ⟨hne, v, f, F, rfl, by rw [heq]; exact hrot⟩ (hno [] hlast_row (kd, v :: f :: F) S' rfl)
    have hno' : K16.NoJS 7 ((kd, v :: R) :: S') := fun U R0 R1 W h =>
      hno (hlast_row :: U) R0 R1 W (by simp [h])
    have ih := noJSAlongJ_of_noJS_piece S' rest ((v :: R).getLast (List.cons_ne_nil v R)) (kd, v :: R)
      (List.cons_ne_nil v R) rfl hno'
      (fun x hx => hle1 x (List.mem_cons_of_mem _ hx))
      (fun x hx => hneS x (List.mem_cons_of_mem _ hx))
      (fun l hl => hrest l (by
        rcases hl with ⟨r, hr, hrne, hrl⟩ | rfl
        · exact Or.inl ⟨r, List.mem_cons_of_mem _ hr, hrne, hrl⟩
        · exact Or.inl ⟨(kd, v :: R), List.mem_cons_self, List.cons_ne_nil v R, rfl⟩))
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hkd with rfl | rfl
    · exact ⟨hstep, ih⟩
    · exact ⟨hstep, ih⟩

set_option maxHeartbeats 600000 in
private theorem capF_le_of_hcaps {caps : List (List ℕ)} (hcaps : ∀ row ∈ caps, ∀ v ∈ row, v ≤ 200)
    (t x : ℕ) : capF caps t x ≤ 200 := by
  unfold capF
  by_cases ht : t < caps.length
  · have h1 : caps.getD t [] = caps[t]'ht := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
    rw [h1]
    by_cases hx : x < (caps[t]'ht).length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some]
      exact hcaps _ (List.getElem_mem ht) _ (List.getElem_mem hx)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact Nat.zero_le _
  · have h1 : caps.getD t [] = [] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [h1]; exact Nat.zero_le _

private theorem PRl_getD_le_of_hPR {PRl : List ℕ} (hPR : ∀ v ∈ PRl, v ≤ 200) (x : ℕ) : PRl.getD x 0 ≤ 200 := by
  by_cases hx : x < PRl.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some]
    exact hPR _ (List.getElem_mem hx)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact Nat.zero_le _

private theorem pieceLenOk_piece :
    ∀ (S rest : List TRow) (r : ℕ), r + S.length < 250 → (∀ x ∈ S, x.1 ≤ 1) →
      (∀ r', r' = r + S.length → PieceLenOk r' rest) → PieceLenOk r (S ++ rest)
  | [], rest, r, _, _, hrest => hrest r (by simp)
  | (kd, Q) :: S', rest, r, hlen, hle1, hrest => by
    have hkd : kd ≤ 1 := hle1 _ List.mem_cons_self
    have ih := pieceLenOk_piece S' rest (r + 1) (by simp only [List.length_cons] at hlen; omega)
      (fun x hx => hle1 x (List.mem_cons_of_mem _ hx))
      (fun r' hr' => hrest r' (by simp only [List.length_cons]; omega))
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hkd with rfl | rfl
    · exact ⟨by omega, ih⟩
    · exact ⟨by omega, ih⟩

private theorem pieceLenOk_flatJ :
    ∀ (Post : List (List TRow)),
      (∀ L ∈ Post, L.length < 250 ∧ (∀ x ∈ L, x.1 ≤ 1) ∧ L ≠ []) →
      ∀ r < 250, PieceLenOk r (flatJ Post)
  | [], _, r, hr => hr
  | L :: Post', hP, r, hr => by
    have ⟨hlen, hle1, hne⟩ := hP L List.mem_cons_self
    obtain ⟨⟨kd0, Q0⟩, S', rfl⟩ := List.exists_cons_of_ne_nil hne
    show PieceLenOk r ((2, Q0) :: (S' ++ flatJ Post'))
    refine ⟨hr, pieceLenOk_piece S' (flatJ Post') 1 (by simp only [List.length_cons] at hlen; omega)
      (fun x hx => hle1 x (List.mem_cons_of_mem _ hx)) (fun r' hr' => ?_)⟩
    exact pieceLenOk_flatJ Post' (fun M hM => hP M (List.mem_cons_of_mem _ hM)) r' (by simp only [List.length_cons] at hlen; omega)

set_option maxHeartbeats 3200000 in
theorem triple_jv {caps : List (List ℕ)} {PRl : List ℕ} {qs : List Q}
    {R : Rules} {V W bm fuel sm : ℕ} {gs : List (ℕ × ℕ × ℕ)} {js : Bool}
    (fixed : caps = T5901.D16tab)
    (allowed : Seven.Pocket.Ready qs R V W bm)
    (strong : Seven.Ridge.Ready qs R V W bm)
    (compat : Seven.Clasp.Ready qs R V W bm)
    (count : qs.length = 2 ∨ qs.length = 3)
    (heq : ∀ i, i+1 < qs.length → qs.getD i dq = qs.getD (i+1) dq)
    (seri : ∀ i, i < qs.length → (qs.getD i dq).1.1 ≠ 0)
    (hrp : R.rp = 0) (ho9 : R.oi = 9)
    (fence : Seven.Rim.Fence qs (V : ℤ) W bm)
    (hne : qs ≠ []) (hnp : qs.length ≤ 10) (hV : V ≤ 500) (hW : W ≤ 200) (hbm : bm < 16)
    (hfuel : fuel < 2 ^ 31)
    (hcaps : ∀ row ∈ caps, ∀ v ∈ row, v ≤ 200) (hPR : ∀ v ∈ PRl, v ≤ 200)
    (hspecs : ∀ q ∈ qs, q.1.1 < 16 ∧ q.1.2.1 < 256 ∧ q.1.2.2 < 256)
    (hS : maxLeN (kdF (qs.map Prod.fst)) qs.length ≤ 14)
    (hsm : sm = maxLeN (kdF (qs.map Prod.fst)) qs.length)
    (hsm_le : ∀ q ∈ qs, q.1.1 ≤ sm + 1)
    (hc : J16.CapsOKV 7 (capF caps) (fun x => PRl.getD x 0) W sm qs)
    (hR : ∀ i < qs.length, vloF R i = (qs.getD i dq).2.1 ∧ vhiF R i = (qs.getD i dq).2.2)
    (hpa : 0 < R.pa) (hab : R.pa ≤ R.pb) (hXL : 2 * R.ph ≤ 6 * (R.pb - R.pa) + 5 * R.pa)
    (habh : R.pa ≤ 100 ∧ R.pb ≤ 100 ∧ R.ph ≤ 100) (hrp_lt : R.rp < 256) (hoi_lt : R.oi < 256)
    (hoi_ne : R.oi + 1 < qs.length → (qs.getD R.oi dq).1.1 ≠ 0)
    (hoi_eq : R.oi + 1 < qs.length → qs.getD R.oi dq = qs.getD (R.oi + 1) dq)
    (hclip : R.clip = true → ∀ q ∈ qs, q.1.1 = 0 → 0 ≤ q.2.1)
    (hvlo_bd : ∀ i < qs.length, -2 ^ 27 ≤ vloF R i ∧ vloF R i ≤ 2 ^ 27)
    (hvhi_bd : ∀ i < qs.length, -2 ^ 27 ≤ vhiF R i ∧ vhiF R i ≤ 2 ^ 27)
    (gpos : ∀ g ∈ gs, 0 < g.2.2)
    (hs : Adaptive gs (fun ps l r =>
      Wallet.jSearch caps PRl (qs.map Prod.fst) R V W bm fuel ps js l r &&
      RidgeWallet.jSearch caps PRl (qs.map Prod.fst) R V W bm fuel ps js l r &&
      ClaspWallet.jSearch caps PRl (qs.map Prod.fst) R V W bm fuel ps js l r)) :
    JV 7 qs (V : ℤ) W bm := by
  subst hsm
  have hRun : RunOK 7 qs W (maxLeN (kdF (qs.map Prod.fst)) qs.length) (capF caps) (fun x => PRl.getD x 0)
      (kdF (qs.map Prod.fst)) (loF (qs.map Prod.fst)) (hiF (qs.map Prod.fst))
      (fun i y x => decide (x ≤ BfOf 7 (capF caps) (fun x => PRl.getD x 0) qs i y))
      (fun i u y x => decide (x ≤ bestStep (capF caps) (fun x => PRl.getD x 0) 6 (u + 1, 0, 0)
        (BfOf 7 (capF caps) (fun x => PRl.getD x 0) qs i) y))
      (fun i b r d x => decide (x ≤ fG (capF caps) (fun x => PRl.getD x 0)
          (BfOf 7 (capF caps) (fun x => PRl.getD x 0) qs i) (loF (qs.map Prod.fst) i) (hiF (qs.map Prod.fst) i) (vloF R i) b r d) &&
        (!R.clip || decide (0 ≤ fG (capF caps) (fun x => PRl.getD x 0)
          (BfOf 7 (capF caps) (fun x => PRl.getD x 0) qs i) (loF (qs.map Prod.fst) i) (hiF (qs.map Prod.fst) i) (vloF R i) b r d)))
      R := by
    refine ⟨by omega, hc, hsm_le, fun _ _ => ⟨rfl, rfl, rfl⟩, hR, hpa, hab, hXL, hoi_ne, hclip,
      fun i y x _ _ hx => decide_eq_true hx,
      fun i u y x _ _ _ hx => decide_eq_true hx,
      fun i b r d x _ _ _ hx hcl => ?_⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    refine ⟨hx, ?_⟩
    by_cases h : R.clip = true
    · exact Or.inr (hcl h)
    · exact Or.inl (Bool.eq_false_iff.mpr h)
  have hP_le : ∀ t x, capF caps t x ≤ 200 := capF_le_of_hcaps hcaps
  have hPR_le : ∀ x, PRl.getD x 0 ≤ 200 := PRl_getD_le_of_hPR hPR
  have hspecs_lt : ∀ j < qs.length, loF (qs.map Prod.fst) j < 256 ∧ hiF (qs.map Prod.fst) j < 256 := by
    intro j hj
    have hsp := hspecs (qs[j]'hj) (List.getElem_mem hj)
    have hlt_m : j < (qs.map Prod.fst).length := by simp [hj]
    unfold loF hiF
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_m, Option.getD_some]
    simp [hsp.2.1, hsp.2.2]
  have hoi_kd_ne : R.oi + 1 < qs.length → kdF (qs.map Prod.fst) R.oi ≠ 0 := by
    intro hlt
    have hne' := hoi_ne hlt
    have hj : R.oi < qs.length := by omega
    have hlt_m : R.oi < (qs.map Prod.fst).length := by simp [hj]
    unfold kdF
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_m, Option.getD_some]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at hne'
    simpa using hne'
  by_contra hfail
  obtain ⟨Ls, hce, hmin, hnf, hRank, hnoJS, kd0, R1, S1, Post1, rfl⟩ :=
    exists_nf_noJS R.rp R.pa R.pb R.ph R.oi count heq seri hrp ho9 hfail
  obtain ⟨q0, qpost, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hfa := List.forall₂_cons.mp hce.1
  have M : J16.MinAtV 7 (q0 :: qpost) (V : ℤ) W bm [] [] q0 ((kd0, List.range' 1 7 :: R1) :: S1) qpost Post1 :=
    ⟨rfl, List.Forall₂.nil, hfa.1, hfa.2, hce.2.1, hce.2.2.1, hce.2.2.2, hmin⟩
  have hnf' : NF 7 (q0 :: qpost) R.rp R.pa R.pb R.ph R.oi ([] ++ ((kd0, List.range' 1 7 :: R1) :: S1) :: Post1) := by
    simpa using hnf
  have hseq := M.hS.1.1.isSeq
  obtain ⟨⟨hR1, hperm, hdoor, hpw⟩, _⟩ := rowOk_of_split (by omega) (u := []) hseq
  have hend := Seven.Balance.path_tail (enc := encB 7) (gi := 0) (gr := 0) seri hRun Post1 qpost [] [] q0 _ M hnf' hRank
  have hm0 : q0.1.1 ≠ 0 → -((7 - 1 : ℕ) : ℤ) < valK 7 ((kd0, List.range' 1 7 :: R1) :: S1) := by
    intro h0
    have h1 := J15.valK_single_gt (k := 7) (kd := kd0) (v := List.range' 1 7) (by omega) hR1
    cases S1 with
    | nil => exact h1
    | cons y w'' =>
      have h2 := M.rec_lt h0 (u := [(kd0, List.range' 1 7 :: R1)]) (x := y) (w := w'') rfl (by simp)
      linarith
  have hinner := Seven.Balance.path_inner (enc := encB 7) (gi := 0) (gr := 0) seri hRun M hnf' hRank hend S1
    [(kd0, List.range' 1 7 :: R1)] (-6) 0 0 rfl (by simp) hm0 (J16.potI_one R.pa R.pb R.ph _)
  have f2 : linksT [(kd0, List.range' 1 7 :: R1)] = 0 := rfl
  have f3 : [(kd0, List.range' 1 7 :: R1)].length = 1 := rfl
  have f4 : holesT 7 [(kd0, List.range' 1 7 :: R1)] = 5 - R1.length := by simp [holesT]
  have f7 : firstB ((kd0, List.range' 1 7 :: R1) :: S1) = List.range' 1 7 := rfl
  have f8 := lastB_snoc [] kd0 (List.range' 1 7) R1
  have f9 : blocksR [(kd0, List.range' 1 7 :: R1)] = List.range' 1 7 :: R1 := by simp [blocksR]
  rw [List.nil_append] at f8
  rw [f2, f3, f4, f7, f8, f9] at hinner
  simp only [List.map_nil, List.sum_nil, sub_zero, Nat.sub_zero, List.length_nil] at hinner
  have hA_true := J16.along_map2 (G3 := fun _ _ _ => True) (E3 := fun _ _ _ => True)
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) (S1 ++ flatJ Post1)
    0 0 1 (5 - R1.length) V W (-6) 0 0 (List.range' 1 7)
    ((List.range' 1 7 :: R1).getLast (List.cons_ne_nil _ _)) (List.range' 1 7 :: R1) hinner hinner
  obtain ⟨index, limit, fine⟩ := J16.along_gates gs gpos (S1 ++ flatJ Post1)
    0 0 1 (5 - R1.length) V W (-6) 0 0 (List.range' 1 7)
    ((List.range' 1 7 :: R1).getLast (List.cons_ne_nil _ _)) (List.range' 1 7 :: R1) hA_true
  obtain ⟨pattern, tp, ⟨hgs, hgs_len⟩, toGate, toEarly, hSearch⟩ := hs index limit
  have hP := J16.along_map2 (G3 := GateL pattern tp) (E3 := EarlyL pattern tp)
    (fun i r k h _ => toGate i r k h) (fun i r k h _ => toEarly i r k h)
    (S1 ++ flatJ Post1) 0 0 1 (5 - R1.length) V W (-6) 0 0 (List.range' 1 7)
    ((List.range' 1 7 :: R1).getLast (List.cons_ne_nil _ _)) (List.range' 1 7 :: R1) fine fine
  have hrun_false : (Wallet.runJointPart
      (buildJoint caps PRl ((q0 :: qpost).map Prod.fst) R V W bm fuel pattern js) tp && RidgeWallet.runJointPart
      (buildJoint caps PRl ((q0 :: qpost).map Prod.fst) R V W bm fuel pattern js) tp && ClaspWallet.runJointPart
      (buildJoint caps PRl ((q0 :: qpost).map Prod.fst) R V W bm fuel pattern js) tp) = false := by
    simpa only [Wallet.jSearch, RidgeWallet.jSearch, ClaspWallet.jSearch, beq_self_eq_true, ite_true] using hSearch

  have hbud : Bud bm 0 [] ((List.range' 1 7 :: R1) ++ blocksR (S1 ++ flatJ Post1)) := by
    have e : (List.range' 1 7 :: R1) ++ blocksR (S1 ++ flatJ Post1) =
        blocksR ((((kd0, List.range' 1 7 :: R1) :: S1) :: Post1).flatten) := by
      rw [blocksR_append, blocksR_flatJ]
      show _ = blocksR (((kd0, List.range' 1 7 :: R1) :: S1) ++ Post1.flatten)
      rw [blocksR_append, J15.blocksR_cons, List.append_assoc]
    have hsh := hce.2.1; unfold Sh at hsh; unfold Bud; rw [e, List.nil_append]
    have hcls0 : clsCount [] = 0 := rfl; omega
  have hnoJS_along : NoJSAlongJ ((List.range' 1 7 :: R1).getLast (List.cons_ne_nil _ _)) (S1 ++ flatJ Post1) := by
    apply noJSAlongJ_of_noJS_piece S1 (flatJ Post1) _ (kd0, List.range' 1 7 :: R1) (List.cons_ne_nil _ _) rfl
      (hnoJS _ List.mem_cons_self)
      (fun x hx => M.hS.1.1.le_one x (List.mem_cons_of_mem _ hx))
      (fun x hx => M.hS.1.1.isSeq.pieces_ne x (List.mem_cons_of_mem _ hx))
    intro l _
    apply noJSAlongJ_flatJ Post1
    intro L hL
    have hLmem : L ∈ (((kd0, List.range' 1 7 :: R1) :: S1) :: Post1) := List.mem_cons_of_mem _ hL
    obtain ⟨qL, _, hqL⟩ := J15.forall₂_mem hfa.2 L hL
    exact ⟨hnoJS L hLmem, hqL.1.1.le_one, hqL.1.1.isSeq.pieces_ne, hqL.1.1.ne_nil⟩
  have hpiece_len : ∀ q L, q ∈ q0 :: qpost → IsPieceV 7 q L → wtK 7 L ≤ W → L.length < 250 := by
    intro q L hq hL hwt
    by_cases h0 : q.1.1 = 0
    · have hring := hc.ring q hq h0 L hL (by unfold wtK at hwt; omega)
      dsimp only at hring
      have := hPR_le (holesT 7 L); omega
    · have hw := hL.1; unfold IsPieceW at hw; rw [ite_eq_right h0] at hw
      have hsmq := hsm_le q hq
      have hcap := hc.seq (linksT L) (by omega) L hw.1 hw.2.2.1 rfl (by unfold wtK at hwt; omega)
      have := hP_le (linksT L) (holesT 7 L); omega
  have hS1_len : ((kd0, List.range' 1 7 :: R1) :: S1).length < 250 := by
    have hsW := M.sumW
    exact hpiece_len q0 _ List.mem_cons_self M.hS.1 (by omega)
  have hplen : PieceLenOk 1 (S1 ++ flatJ Post1) := by
    apply pieceLenOk_piece S1 (flatJ Post1) 1 (by simp only [List.length_cons] at hS1_len; omega)
      (fun x hx => M.hS.1.1.le_one x (List.mem_cons_of_mem _ hx))
    intro r' hr'
    apply pieceLenOk_flatJ Post1 _ r' (by simp only [List.length_cons] at hS1_len; omega)
    intro L hL
    obtain ⟨qL, hqL_mem, hqL⟩ := J15.forall₂_mem hfa.2 L hL
    have hL_wt : wtK 7 L ≤ W := by
      have hle_sum : ∀ (l : List ℕ) x, x ∈ l → x ≤ l.sum := fun l => by
        induction l with
        | nil => simp
        | cons a t ih =>
          intro x hx; rcases List.mem_cons.mp hx with rfl | h
          · simp
          · have := ih x h; simp; omega
      have h1 : wtK 7 L ≤ (Post1.map (wtK 7)).sum := hle_sum _ _ (List.mem_map_of_mem hL)
      have := M.sumW; omega
    exact ⟨hpiece_len qL L (List.mem_cons_of_mem _ hqL_mem) hqL.1 hL_wt,
      hqL.1.1.le_one, hqL.1.1.ne_nil⟩
  have h5R1_le_W : 5 - R1.length ≤ W := by
    have h1 : 5 - R1.length ≤ wtK 7 ((kd0, List.range' 1 7 :: R1) :: S1) := by
      unfold wtK
      have h2 := PS.holesT_append (k := 7) [(kd0, List.range' 1 7 :: R1)] S1
      simp only [List.cons_append, List.nil_append] at h2
      rw [f4] at h2; omega
    have h3 := M.sumW; simp only [List.map_nil, List.sum_nil] at h3; omega

  set bj := buildJoint caps PRl ((q0 :: qpost).map Prod.fst) R V W bm fuel pattern js
  set ds := digs bj.gs tp
  obtain ⟨ctx, hctx_def⟩ : ∃ ctx : MeritJ16Ctx, ctx = { bj.ctx0 with
    gatePi := ByteArray.mk (Array.ofFn (n := ds.length) fun i => UInt8.ofNat (ds[i.val]!.1)),
    gateR  := ByteArray.mk (Array.ofFn (n := ds.length) fun i => UInt8.ofNat (ds[i.val]!.2.1)),
    gateMod := packU16Arr (Array.ofFn (n := ds.length) fun i => UInt32.ofNat (ds[i.val]!.2.2.1)),
    gateDig := packU16Arr (Array.ofFn (n := ds.length) fun i => UInt32.ofNat (ds[i.val]!.2.2.2)),
    ng := UInt32.ofNat ds.length } := ⟨_, rfl⟩
  have hvc : ValidJCtx caps PRl (q0 :: qpost) R W bm pattern js tp ctx := by
    rw [hctx_def]
    exact buildJoint_valid (caps := caps) (PRl := PRl) (qs := q0 :: qpost) (R := R)
      (V := V) (W := W) (bm := bm) (fuel := fuel) (gs := pattern) (js := js) (tp := tp)
      hnp hW hS hcaps hPR hspecs habh hgs hgs_len
  have hlive0 : liveFast ctx (UInt32.ofNat 0) (UInt32.ofNat 0) (UInt32.ofNat 1)
      (UInt32.ofNat (5 - R1.length)) (Int64.ofInt V) (UInt32.ofNat W) (Int64.ofInt (-6)) = true :=
    liveFast_of_along hvc hnp hW hS hcaps hPR hRun (by simp) (by omega) (by omega) (by omega)
      (le_refl W) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by
        have haux : ∀ n, kdF ((q0 :: qpost).map Prod.fst) 0 ≤ maxLeN (kdF ((q0 :: qpost).map Prod.fst)) n := by
          intro n; induction n with | zero => exact le_refl _ | succ n ih => exact le_trans ih (le_max_left _ _)
        exact haux (q0 :: qpost).length)
      (fun h0 => Nat.pos_of_ne_zero h0) hP
  have hmk_bit : ((computeMask ctx 0 0 1 0 (Int64.ofInt V) (UInt32.ofNat W) (-6)).toNat >>> R1.length) % 2 = 1 :=
    computeMask_bit_of_live (ctx := ctx) (i := 0) (t := 0) (r := 1) (d := 0) (b := W)
      (j := R1.length) (a := Int64.ofInt V) (m := (-6 : Int64))
      (by omega) (by omega) hW (by omega) (by omega) (by simpa using hlive0)
  have hmk_ne : ¬ (computeMask ctx 0 0 1 0 (Int64.ofInt V) (UInt32.ofNat W) (-6) == 0) = true := by
    simp only [beq_iff_eq]; intro h0; rw [h0] at hmk_bit; simp at hmk_bit
  have hst_eq : bj.st = UInt32.ofNat (encB 7 (List.range' 1 7)) := by
    dsimp only [bj, buildJoint]
    exact congrArg UInt32.ofNat ((PS.encB_enc 7 (by omega) (by omega)).st_eq).symm
  have hM0_sz : (ByteArray.mk (Array.replicate bj.sz 0)).size = (permCodes 7 7).length := by
    simp [ByteArray.size, bj, buildJoint]
  have hM0_get : ∀ j, (ByteArray.mk (Array.replicate bj.sz 0)).get! j = 0 := fun j =>
    S.get!_marks0 bj.sz j
  have hzero : (walkJFast ctx (fun n e du M' =>
      Wallet.go ctx (UInt32.ofNat (encB 7 (List.range' 1 7))) (UInt32.ofNat (encB 7 (List.range' 1 7))) (UInt32.ofNat (encB 7 (List.range' 1 7))) (UInt32.ofNat (encB 7 (List.range' 1 7))) n (UInt32.ofNat fuel) (packSt 0 0 1 n (UInt32.ofNat W) du (UInt32.ofNat (encB 7 (List.range' 1 7))) e)
        (packI32Pair (Int64.ofInt V) (-6)) 0 M')
      (UInt8.ofNat 1) 6 (computeMask ctx 0 0 1 0 (Int64.ofInt V) (UInt32.ofNat W) (-6))
      0 (UInt32.ofNat (encB 7 (List.range' 1 7))) (ByteArray.mk (Array.replicate bj.sz 0))).size = 0 := by
    apply walkJFast_complete hvc hbm _ (fun n e du' M'' hM'' => fuse_id ctx fuel (UInt32.ofNat (encB 7 (List.range' 1 7))) (UInt32.ofNat (encB 7 (List.range' 1 7))) (UInt32.ofNat (encB 7 (List.range' 1 7))) (UInt32.ofNat (encB 7 (List.range' 1 7))) n _ _ _ M'' (by omega) hM'')
      (UInt8.ofNat 1) 1 (le_of_eq (J15.toNat_ofNat8 (by omega)))
      R1 6 _ 0 (List.range' 1 7) (ByteArray.mk (Array.replicate bj.sz 0)) [] [] (blocksR (S1 ++ flatJ Post1))
      (by decide) (by omega) hmk_bit (by omega) hperm hdoor hM0_sz
      (PS.minv_marks0 (encB 7) (fun i => (ciTab 7 (permCodes 7 7))[i]!) bj.sz)
      (fun j hj => by rw [hM0_get] at hj; exact absurd hj (by decide))
      (fun j => by rw [hM0_get]; decide) (by simp) (by simp) (by simp) hpw hbud
    intro M' du' hM'sz hdu' hM' hC' hB' hbud'
    have h0_pair : (0 : UInt64) = packI32Pair (Int64.ofInt 0) (Int64.ofInt 0) := by decide
    have hneg6 : (-6 : Int64) = Int64.ofInt (-6) := rfl
    have h0_u : (0 : UInt32) = UInt32.ofNat 0 := rfl
    have h1_u : (1 : UInt32) = UInt32.ofNat 1 := rfl
    rw [h0_pair, hneg6, h0_u, h1_u]
    exact fuse_complete fixed hvc hnp hW hS hbm hcaps hPR habh hrp_lt hoi_lt hoi_kd_ne hvlo_bd hvhi_bd hspecs_lt hRun
      (S1 ++ flatJ Post1) fuel (List.range' 1 7) (List.range' 1 7) (List.range' 1 7) (List.range' 1 7) (UInt32.ofNat (6 - 1 - R1.length)) 0 0 1 (5 - R1.length) W du' V (-6) 0 0
      (List.range' 1 7) ((List.range' 1 7 :: R1).getLast (List.cons_ne_nil _ _))
      (List.range' 1 7 :: R1) (List.range' 1 7 :: R1) M'
      hfuel (by simp) (by omega) hplen h5R1_le_W (le_refl W) (by omega)
      hdu' (fun h0 => Nat.pos_of_ne_zero h0) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (hperm _ (List.getLast_mem _)) (PS.permW_range' 7) hperm hperm hM'sz
      (by simpa using hM') (by simpa using hC') hB' hbud' (fun _ => hnoJS_along) (Seven.Rim.allPieces fence M) (Ride.start M) (Seven.Splice.allPieces M (List.cons_ne_nil _ _) (List.range' 1 7) (List.range' 1 7) (List.range' 1 7) (List.range' 1 7)) (allowed M hnf' hRank) hP
  have htrue : Wallet.runJointPart bj tp = true := by
    unfold Wallet.runJointPart
    change (if (computeMask _ 0 0 1 0 (Int64.ofInt V) (UInt32.ofNat W) (-6) == 0) = true then false
      else (walkJFast _ (fun n e du M' =>
        Wallet.go _ bj.st bj.st bj.st bj.st n (UInt32.ofNat fuel) (packSt 0 0 1 n (UInt32.ofNat W) du bj.st e)
          (packI32Pair (Int64.ofInt V) (-6)) 0 M')
        (UInt8.ofNat 1) 6 (computeMask _ 0 0 1 0 (Int64.ofInt V) (UInt32.ofNat W) (-6))
        0 bj.st (ByteArray.mk (Array.replicate bj.sz 0))).usize == 0) = true
    rw [← hctx_def, ite_eq_right hmk_ne, hst_eq]
    exact (ba_usize_eq_zero_iff (by omega)).mpr hzero
  have hzeroR : (walkJFast ctx (fun n e du M' =>
      RidgeWallet.go ctx (UInt32.ofNat (encB 7 (List.range' 1 7))) (UInt32.ofNat (encB 7 (List.range' 1 7))) (UInt32.ofNat (encB 7 (List.range' 1 7))) (UInt32.ofNat (encB 7 (List.range' 1 7))) n (UInt32.ofNat fuel) (packSt 0 0 1 n (UInt32.ofNat W) du (UInt32.ofNat (encB 7 (List.range' 1 7))) e)
        (packI32Pair (Int64.ofInt V) (-6)) 0 M')
      (UInt8.ofNat 1) 6 (computeMask ctx 0 0 1 0 (Int64.ofInt V) (UInt32.ofNat W) (-6))
      0 (UInt32.ofNat (encB 7 (List.range' 1 7))) (ByteArray.mk (Array.replicate bj.sz 0))).size = 0 := by
    apply walkJFast_complete hvc hbm _ (fun n e du' M'' hM'' => RidgeWalletSound.fuse_id ctx fuel (UInt32.ofNat (encB 7 (List.range' 1 7))) (UInt32.ofNat (encB 7 (List.range' 1 7))) (UInt32.ofNat (encB 7 (List.range' 1 7))) (UInt32.ofNat (encB 7 (List.range' 1 7))) n _ _ _ M'' (by omega) hM'')
      (UInt8.ofNat 1) 1 (le_of_eq (J15.toNat_ofNat8 (by omega)))
      R1 6 _ 0 (List.range' 1 7) (ByteArray.mk (Array.replicate bj.sz 0)) [] [] (blocksR (S1 ++ flatJ Post1))
      (by decide) (by omega) hmk_bit (by omega) hperm hdoor hM0_sz
      (PS.minv_marks0 (encB 7) (fun i => (ciTab 7 (permCodes 7 7))[i]!) bj.sz)
      (fun j hj => by rw [hM0_get] at hj; exact absurd hj (by decide))
      (fun j => by rw [hM0_get]; decide) (by simp) (by simp) (by simp) hpw hbud
    intro M' du' hM'sz hdu' hM' hC' hB' hbud'
    have h0_pair : (0 : UInt64) = packI32Pair (Int64.ofInt 0) (Int64.ofInt 0) := by decide
    have hneg6 : (-6 : Int64) = Int64.ofInt (-6) := rfl
    have h0_u : (0 : UInt32) = UInt32.ofNat 0 := rfl
    have h1_u : (1 : UInt32) = UInt32.ofNat 1 := rfl
    rw [h0_pair, hneg6, h0_u, h1_u]
    exact RidgeWalletSound.fuse_complete fixed hvc hnp hW hS hbm hcaps hPR habh hrp_lt hoi_lt hoi_kd_ne hvlo_bd hvhi_bd hspecs_lt hRun
      (S1 ++ flatJ Post1) fuel (List.range' 1 7) (List.range' 1 7) (List.range' 1 7) (List.range' 1 7) (UInt32.ofNat (6 - 1 - R1.length)) 0 0 1 (5 - R1.length) W du' V (-6) 0 0
      (List.range' 1 7) ((List.range' 1 7 :: R1).getLast (List.cons_ne_nil _ _))
      (List.range' 1 7 :: R1) (List.range' 1 7 :: R1) M'
      hfuel (by simp) (by omega) hplen h5R1_le_W (le_refl W) (by omega)
      hdu' (fun h0 => Nat.pos_of_ne_zero h0) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (hperm _ (List.getLast_mem _)) (PS.permW_range' 7) hperm hperm hM'sz
      (by simpa using hM') (by simpa using hC') hB' hbud' (fun _ => hnoJS_along) (Seven.Rim.allPieces fence M) (Ride.start M) (Seven.Splice.allPieces M (List.cons_ne_nil _ _) (List.range' 1 7) (List.range' 1 7) (List.range' 1 7) (List.range' 1 7)) (strong M hnf' hRank) hP
  have htrueR : RidgeWallet.runJointPart bj tp = true := by
    unfold RidgeWallet.runJointPart
    change (if (computeMask _ 0 0 1 0 (Int64.ofInt V) (UInt32.ofNat W) (-6) == 0) = true then false
      else (walkJFast _ (fun n e du M' =>
        RidgeWallet.go _ bj.st bj.st bj.st bj.st n (UInt32.ofNat fuel) (packSt 0 0 1 n (UInt32.ofNat W) du bj.st e)
          (packI32Pair (Int64.ofInt V) (-6)) 0 M')
        (UInt8.ofNat 1) 6 (computeMask _ 0 0 1 0 (Int64.ofInt V) (UInt32.ofNat W) (-6))
        0 bj.st (ByteArray.mk (Array.replicate bj.sz 0))).usize == 0) = true
    rw [← hctx_def, ite_eq_right hmk_ne, hst_eq]
    exact (ba_usize_eq_zero_iff (by omega)).mpr hzeroR
  have hzeroC : (walkJFast ctx (fun n e du M' =>
      ClaspWallet.go ctx (UInt32.ofNat (encB 7 (List.range' 1 7))) (UInt32.ofNat (encB 7 (List.range' 1 7))) (UInt32.ofNat (encB 7 (List.range' 1 7))) (UInt32.ofNat (encB 7 (List.range' 1 7))) n (UInt32.ofNat fuel) (packSt 0 0 1 n (UInt32.ofNat W) du (UInt32.ofNat (encB 7 (List.range' 1 7))) e)
        (packI32Pair (Int64.ofInt V) (-6)) 0 M')
      (UInt8.ofNat 1) 6 (computeMask ctx 0 0 1 0 (Int64.ofInt V) (UInt32.ofNat W) (-6))
      0 (UInt32.ofNat (encB 7 (List.range' 1 7))) (ByteArray.mk (Array.replicate bj.sz 0))).size = 0 := by
    apply walkJFast_complete hvc hbm _ (fun n e du' M'' hM'' => ClaspWalletSound.fuse_id ctx fuel (UInt32.ofNat (encB 7 (List.range' 1 7))) (UInt32.ofNat (encB 7 (List.range' 1 7))) (UInt32.ofNat (encB 7 (List.range' 1 7))) (UInt32.ofNat (encB 7 (List.range' 1 7))) n _ _ _ M'' (by omega) hM'')
      (UInt8.ofNat 1) 1 (le_of_eq (J15.toNat_ofNat8 (by omega)))
      R1 6 _ 0 (List.range' 1 7) (ByteArray.mk (Array.replicate bj.sz 0)) [] [] (blocksR (S1 ++ flatJ Post1))
      (by decide) (by omega) hmk_bit (by omega) hperm hdoor hM0_sz
      (PS.minv_marks0 (encB 7) (fun i => (ciTab 7 (permCodes 7 7))[i]!) bj.sz)
      (fun j hj => by rw [hM0_get] at hj; exact absurd hj (by decide))
      (fun j => by rw [hM0_get]; decide) (by simp) (by simp) (by simp) hpw hbud
    intro M' du' hM'sz hdu' hM' hC' hB' hbud'
    have h0_pair : (0 : UInt64) = packI32Pair (Int64.ofInt 0) (Int64.ofInt 0) := by decide
    have hneg6 : (-6 : Int64) = Int64.ofInt (-6) := rfl
    have h0_u : (0 : UInt32) = UInt32.ofNat 0 := rfl
    have h1_u : (1 : UInt32) = UInt32.ofNat 1 := rfl
    rw [h0_pair, hneg6, h0_u, h1_u]
    exact ClaspWalletSound.fuse_complete fixed hvc hnp hW hS hbm hcaps hPR habh hrp_lt hoi_lt hoi_kd_ne hvlo_bd hvhi_bd hspecs_lt hRun
      (S1 ++ flatJ Post1) fuel (List.range' 1 7) (List.range' 1 7) (List.range' 1 7) (List.range' 1 7) (UInt32.ofNat (6 - 1 - R1.length)) 0 0 1 (5 - R1.length) W du' V (-6) 0 0
      (List.range' 1 7) ((List.range' 1 7 :: R1).getLast (List.cons_ne_nil _ _))
      (List.range' 1 7 :: R1) (List.range' 1 7 :: R1) M'
      hfuel (by simp) (by omega) hplen h5R1_le_W (le_refl W) (by omega)
      hdu' (fun h0 => Nat.pos_of_ne_zero h0) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (hperm _ (List.getLast_mem _)) (PS.permW_range' 7) hperm hperm hM'sz
      (by simpa using hM') (by simpa using hC') hB' hbud' (fun _ => hnoJS_along) (Seven.Rim.allPieces fence M) (Ride.start M) (Seven.Splice.allPieces M (List.cons_ne_nil _ _) (List.range' 1 7) (List.range' 1 7) (List.range' 1 7) (List.range' 1 7)) (compat M hnf' hRank) hP
  have htrueC : ClaspWallet.runJointPart bj tp = true := by
    unfold ClaspWallet.runJointPart
    change (if (computeMask _ 0 0 1 0 (Int64.ofInt V) (UInt32.ofNat W) (-6) == 0) = true then false
      else (walkJFast _ (fun n e du M' =>
        ClaspWallet.go _ bj.st bj.st bj.st bj.st n (UInt32.ofNat fuel) (packSt 0 0 1 n (UInt32.ofNat W) du bj.st e)
          (packI32Pair (Int64.ofInt V) (-6)) 0 M')
        (UInt8.ofNat 1) 6 (computeMask _ 0 0 1 0 (Int64.ofInt V) (UInt32.ofNat W) (-6))
        0 bj.st (ByteArray.mk (Array.replicate bj.sz 0))).usize == 0) = true
    rw [← hctx_def, ite_eq_right hmk_ne, hst_eq]
    exact (ba_usize_eq_zero_iff (by omega)).mpr hzeroC
  simp only [htrue, htrueR, htrueC, Bool.and_self, Bool.true_eq_false] at hrun_false

end SuperpermLowerBounds.TrioFlexible
