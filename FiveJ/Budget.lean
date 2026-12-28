import FiveJ.Search
import LowerBounds.J16Along
import FiveJ.Order

namespace SuperpermLowerBounds.Seven.Balance

open J16
open PS (TRow holesT linksT)
open J15 (valK wtK vOf)
variable {k p u : ℕ} {qs : List Q} {V : ℤ} {W B : ℕ} {qpre : List Q}
  {Pre : List (List TRow)} {q : Q} {S : List TRow} {qpost : List Q} {Post : List (List TRow)}

theorem tail_le (S : List TRow) (Post : List (List TRow))
    (hord : Ranked k p u (S::Post).length (S::Post)) :
    (u : ℤ) * (Post.map (valK k)).sum - (p : ℤ) * (Post.map (wtK k)).sum ≤
      (Post.length : ℤ) * price k p u S := by
  induction Post generalizing S
  · simp
  rename_i Y Post ih
  have ha := hord 0 (by simp)
  change price k p u Y ≤ price k p u S at ha
  have hb : Ranked k p u (Y::Post).length (Y::Post) := by
    intro i hi
    have hh := hord (i+1) (by simp only [List.length_cons] at hi ⊢; omega)
    exact hh
  have hm := mul_le_mul_of_nonneg_left ha (show 0 ≤ (Post.length : ℤ) by omega)
  have he := ih Y hb
  simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
  unfold price at *
  linarith

theorem after_rank {Ys : List (List TRow)}
    (h : Ranked k p u (Pre ++ Ys).length (Pre ++ Ys)) :
    Ranked k p u Ys.length Ys := by
  induction Pre
  · exact h
  rename_i x Pre ih
  apply ih
  intro i hi
  exact h (i+1) (by simp only [List.cons_append,List.length_cons]; omega)

theorem required (M : MinAtV k qs V W B qpre Pre q S qpost Post)
    (hr : Ranked k p u qs.length (Pre ++ S :: Post)) :
    (u : ℤ) * (V - (Pre.map (valK k)).sum) - (p : ℤ) * (W - (Pre.map (wtK k)).sum : ℕ) ≤
      ((qs.length - qpre.length : ℕ) : ℤ) * price k p u S := by
  have en : qs.length = (Pre ++ S :: Post).length := by
    rw [M.hspec,List.length_append,List.length_append,List.length_cons,List.length_cons,
      M.len,M.hPost.length_eq]
  have ed : qs.length - qpre.length = Post.length + 1 := by
    rw [en,List.length_append,List.length_cons,M.len]
    omega
  rw [en] at hr
  have ht := tail_le S Post (after_rank hr)
  have he := mul_le_mul_of_nonneg_left M.sumV (show 0 ≤ (u : ℤ) by omega)
  have hw := M.sumW
  have hf := mul_le_mul_of_nonneg_left
    (show (wtK k S : ℤ) + (Post.map (wtK k)).sum ≤ ((W - (Pre.map (wtK k)).sum : ℕ) : ℤ) by omega)
    (show 0 ≤ (p : ℤ) by omega)
  rw [ed,Nat.cast_add,Nat.cast_one]
  unfold price at *
  linarith

theorem tail_ceiling {sm j b : ℕ} {P : ℕ → ℕ → ℕ} {X : List TRow}
    (hseq : ∀ t, t ≤ sm → PS.SeqCapLt k t (P t) (W+1-(k-1)*t))
    (hX : PS.IsSeq k X) (hx : ∀ x ∈ X, x.1 ≤ 1) (ht : linksT X ≤ j)
    (hj : j ≤ sm) (hb : wtK k X ≤ b) (hb' : b ≤ W) :
    2 * price k p u X ≤ ceiling k p u P j b := by
  have hc := hseq (linksT X) (by omega) X hX hx rfl (by unfold wtK at hb; omega)
  refine le_trans ?_ (seg_le P (k-1) (2*u) (2*(p+u)) (debit k p u) ht hb)
  have he := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hc) (show (0:ℤ) ≤ 2*u by positivity)
  have h2 : k-1-1 = k-2 := by omega
  unfold price debit wtK valK vOf
  rw [h2]
  push_cast
  linarith

theorem upper {X rest : List TRow} {x : TRow} (hk : 4 ≤ k)
    {sm j b : ℕ} {P : ℕ → ℕ → ℕ}
    (hseq : ∀ t, t ≤ sm → PS.SeqCapLt k t (P t) (W+1-(k-1)*t))
    (hX : PS.IsSeq k S) (hx : ∀ y ∈ S, y.1 ≤ 1) (ht : linksT S + 1 ≤ j)
    (hj : j ≤ sm+1) (hb : wtK k S ≤ b) (hb' : b ≤ W)
    (hs : S = X ++ x :: rest) (hne : X ≠ []) :
    2 * price k p u S ≤ segment (k-1) p u (ceiling k p u P) x.1 j
      (linksT X) X.length (holesT k X) b := by
  have he : J15.lk x = x.1 := by
    have h := hx x (by rw [hs]; simp)
    unfold J15.lk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h | h <;> simp [h]
  have h' := PS.linksT_append X x rest hne
  have hv := J15.valK_append (k := k) X x rest hne
  have hw := J15.wtK_append (k := k) X x rest hne
  rw [← hs,he] at hv hw
  have ht' : linksT (x::rest) ≤ j - 1 - linksT X - x.1 := by
    rw [hs,h'] at ht
    unfold J15.lk at he
    omega
  have hbX : wtK k (x::rest) ≤ b - wtK k X - (k-1)*x.1 := by omega
  have htX : PS.IsSeq k (x::rest) := hX.infix (by rw [hs]; exact (List.suffix_append X _).isInfix)
  have heX := tail_ceiling (p:=p) (u:=u) hseq htX
    (fun y hy => hx y (by rw [hs]; simp [hy])) ht' (by omega) hbX (by omega)
  have h1 : k-1+1 = k := by omega
  have hd : price k p u S = price k p u X + price k p u (x::rest) - (debit k p u : ℤ)*x.1 := by
    unfold price debit
    rw [hv,hw,show k-1-1 = k-2 by omega]
    push_cast
    ring
  unfold segment
  rw [h1,hd]
  change _ ≤ 2 * (price k p u X - _) + ceiling k p u P _ (b - wtK k X - (k-1)*x.1)
  linarith

theorem close_ok (M : MinAtV k qs V W B qpre Pre q S qpost Post)
    (hr : Ranked k p u qs.length (Pre ++ S :: Post)) :
    close (k-1) p u qs.length qpre.length (linksT S) S.length (holesT k S)
      (V - (Pre.map (valK k)).sum) (W - (Pre.map (wtK k)).sum) = true := by
  unfold close
  split
  · rfl
  exact decide_eq_true (required M hr)

theorem pass_ok {sm : ℕ} {P : ℕ → ℕ → ℕ} {kd : ℕ → ℕ}
    (hk : 4 ≤ k) (hseq : ∀ t, t ≤ sm → PS.SeqCapLt k t (P t) (W+1-(k-1)*t))
    (M : MinAtV k qs V W B qpre Pre q S qpost Post)
    (hr : Ranked k p u qs.length (Pre ++ S :: Post))
    {X rest : List TRow} {x : TRow}
    (hkd : kd qpre.length = q.1.1) (hj : q.1.1 ≤ sm+1)
    (h0 : q.1.1 ≠ 0) (hs : S = X ++ x :: rest) (hne : X ≠ []) :
    pass (k-1) p u qs.length kd (ceiling k p u P) x.1 qpre.length (linksT X) X.length
      (holesT k X) (V - (Pre.map (valK k)).sum) (W - (Pre.map (wtK k)).sum) = true := by
  unfold pass
  split
  · rfl
  apply decide_eq_true
  rw [hkd]
  have hw := M.hS.1.1
  unfold J15.IsPieceW at hw
  rw [ite_eq_right h0] at hw
  have hw' := M.sumW
  have e := upper (p:=p) (u:=u) (b:=W - (Pre.map (wtK k)).sum) hk hseq hw.1
    hw.2.2.1 (by have := hw.2.2.2; omega) hj (by omega) (by omega) hs hne
  have he := mul_le_mul_of_nonneg_left e (show 0 ≤ ((qs.length - qpre.length : ℕ) : ℤ) by omega)
  linarith only [he, required M hr]

end SuperpermLowerBounds.Seven.Balance
