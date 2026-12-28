import Seven.WalletSound

/- Split a selection of T1 gates by adding a digit. The projection forgets
   that digit on every branch that already has a proof. This specializes
   the final assembly in WalletSound.fuse_jv to the Wallet evaluator. The
   original completeness argument is due to Stefan Djokovic, d8beb42a47aed0ad5d844fea90c327b85500cafa. -/
namespace SuperpermLowerBounds.WalletSound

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

abbrev Grid := List (ℕ × ℕ × ℕ)

def Allowed (gs : Grid) : Prop :=
  (∀ g ∈ gs, g.1 < 16 ∧ g.2.1 < 256 ∧ 0 < g.2.2 ∧ g.2.2 < 65536) ∧ gs.length < 100

def Adaptive (gs : Grid) (vote : Grid → ℕ → ℕ → Bool) : Prop :=
  ∀ t < gprod gs, ∃ (ps : Grid) (p : ℕ), Allowed ps ∧
    (∀ i r k, GateL gs t i r k → GateL ps p i r k) ∧
    (∀ i r k, EarlyL gs t i r k → EarlyL ps p i r k) ∧
    vote ps p (p+1) = false

end SuperpermLowerBounds.WalletSound
