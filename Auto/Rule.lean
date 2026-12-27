import Auto.Step

/-!
# The statement F(s; lo - 1, hi) from the constants

`seqCap_of_auto` is `Cert.seqCap_of_searchC` with the search as constants. The rule is the one of the records `rl`, but it
also stops at `t < s` links if there are more rows than the cap `P t` allows (`codeC`): by the caps for fewer links there is
no such sequence, and without this the labels would not be finitely many.
-/

namespace SuperpermLowerBounds
namespace Auto

open PS (SeqCapLt TRow IsSeq linksT holesT)
open KS (codeF potN potS cutF a1F a2F uF segF RuleK)
open Cert

theorem cutR_mono (rl : ℕ → ℕ → ℕ → ℕ) (A R C : ℕ) : CutMono (cutR rl A R C) := by
  intro t r d m m' M M' h1 h2 h
  unfold cutR at h ⊢
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with ((h | h) | h) | h
  · exact Or.inl (Or.inl (Or.inl (le_trans h h1)))
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr (by linarith))
  · exact Or.inr (le_trans h h1)

/-- The rule `code`, stopped where a sequence with fewer than `s` links would have more rows than its cap. -/
def codeC (P : ℕ → ℕ → ℕ) (s : ℕ) (code : ℕ → ℕ → ℕ → ℕ) (t r d : ℕ) : ℕ :=
  bif Nat.blt t s && Nat.blt (P t d) r then 0 else code t r d

/-- The kind of the first row does not matter. -/
theorem isSeq_first {k : ℕ} {kd kd' : ℕ} {Q : List (List ℕ)} {L : List TRow} (h : IsSeq k ((kd, Q) :: L)) :
    IsSeq k ((kd', Q) :: L) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, h.classes⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.words (kd, Q) List.mem_cons_self
    · exact h.words x (List.mem_cons_of_mem _ hx)
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.pieces_ne (kd, Q) List.mem_cons_self
    · exact h.pieces_ne x (List.mem_cons_of_mem _ hx)
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.size_le (kd, Q) List.mem_cons_self
    · exact h.size_le x (List.mem_cons_of_mem _ hx)
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.doors (kd, Q) List.mem_cons_self
    · exact h.doors x (List.mem_cons_of_mem _ hx)
  · have hl := h.links
    cases L with
    | nil => exact List.isChain_singleton _
    | cons y L => exact List.isChain_cons_cons.mpr (List.isChain_cons_cons.mp hl)

/-- Along a sequence the rule holds with `codeC` too, by the caps for fewer links. -/
theorem ruleK_codeC {P : ℕ → ℕ → ℕ} {s hi : ℕ} (hlow : ∀ j, j < s → SeqCapLt 7 j (P j) (hi + 1))
    {code : ℕ → ℕ → ℕ → ℕ} {fN fS : ℕ → ℕ → ℕ → ℤ} {cut : ℕ → ℕ → ℕ → ℤ → ℤ → Bool}
    (hd : ∀ t r d, code t r d ≠ 0 → d ≤ hi) :
    ∀ (rest pre : List TRow) (m M : ℤ), IsSeq 7 (pre ++ rest) → pre ≠ [] → (∀ x ∈ pre, x.1 ≤ 1) →
      RuleK 7 code fN fS cut (linksT pre) pre.length (holesT 7 pre) m M rest →
      RuleK 7 (codeC P s code) fN fS cut (linksT pre) pre.length (holesT 7 pre) m M rest := by
  have key : ∀ (rest pre : List TRow), IsSeq 7 (pre ++ rest) → (∀ x ∈ pre, x.1 ≤ 1) →
      code (linksT pre) pre.length (holesT 7 pre) ≠ 0 →
      codeC P s code (linksT pre) pre.length (holesT 7 pre) = code (linksT pre) pre.length (holesT 7 pre) := by
    intro rest pre hL ht hne
    unfold codeC
    by_cases hs : linksT pre < s
    · have h := hlow _ hs pre (hL.infix ⟨[], rest, rfl⟩) ht rfl (Nat.lt_succ_of_le (hd _ _ _ hne))
      have e : Nat.blt (P (linksT pre) (holesT 7 pre)) pre.length = false := by
        rw [Bool.eq_false_iff]; simpa [Nat.blt_eq] using h
      rw [e, Bool.and_false, Bool.cond_false]
    · have e : Nat.blt (linksT pre) s = false := by
        rw [Bool.eq_false_iff]; simpa [Nat.blt_eq] using hs
      rw [e, Bool.false_and, Bool.cond_false]
  intro rest
  induction rest with
  | nil =>
    intro pre m M hL hne ht h
    simp only [RuleK] at h ⊢
    rw [key [] pre hL ht (by omega)]
    exact h
  | cons x rest ih =>
    intro pre m M hL hne ht h
    obtain ⟨kd, Q⟩ := x
    simp only [RuleK] at h ⊢
    rw [key _ pre hL ht (by omega)]
    refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
    have e1 : linksT (pre ++ [(kd, Q)]) = linksT pre + kd := by
      rw [PS.linksT_append pre (kd, Q) [] hne]
      have hk := h.1
      show linksT pre + (if kd = 0 then 0 else 1) + 0 = _
      split_ifs <;> omega
    have e2 : holesT 7 (pre ++ [(kd, Q)]) = holesT 7 pre + (7 - 1 - Q.length) := by
      rw [PS.holesT_append, PS.holesT_cons, PS.holesT_nil]; rfl
    have h' := ih (pre ++ [(kd, Q)]) (min m (KS.fK fN fS kd (linksT pre) pre.length (holesT 7 pre)))
      (max M (KS.fK fN fS kd (linksT pre) pre.length (holesT 7 pre))) (by simpa using hL) (by simp)
      (by
        intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact ht y hy
        · rw [List.mem_singleton.mp hy]; exact h.1)
    rw [e1, e2, List.length_append, List.length_singleton] at h'
    exact h' h.2.2.2

/-- Sound for the rule records `rl` of one search. -/
abbrev SR (P : ℕ → ℕ → ℕ) (s : ℕ) (rl : ℕ → ℕ → ℕ → ℕ) (A R C a b h t r d : ℕ) (m M : ℤ) (c : N) : Prop :=
  Snd (codeC P s (codeR rl A R C)) (potN a b h) (potS a b h) (cutR rl A R C) t r d m M c

section Stmt

variable {P : ℕ → ℕ → ℕ} {s lo hi a b h : ℕ} {rl : ℕ → ℕ → ℕ → ℕ} {A R C : ℕ}

/-- **F(s; lo - 1, hi) from six sound states and one evaluation.** -/
theorem seqCap_of_auto (F : WFacts) (hA : A = s + 1) (hC : C = hi + 1) (hRb : ∀ x, x ≤ hi → P s x < R)
    (hp : ∀ t r d, t < A → r ≤ R → d < C → pR P s lo hi a b h rl A R C t r d = true)
    (hlow : ∀ j, j < s → SeqCapLt 7 j (P j) (hi + 1)) (hprev : SeqCapLt 7 s (P s) lo) {f : ℕ → N}
    (hf : ∀ j, j < 6 → SR P s rl A R C a b h 0 1 (5 - j) 0 0 (f j)) (hs : rowS f 0 6 0 63 wsT 0 = true) :
    SeqCapLt 7 s (P s) (hi + 1) := by
  have hst := kstmt_of_auto F hf hs
  refine K16.seqCap_levelK16 (a := a) (b := b) (h := h) (js := true) (by norm_num) hlow hprev ?_
  intro x rest hL hjs hrule
  have hrule' := ruleK_mono' (fun t r d => (codeR_eq hA hC hRb hp t r d).symm)
    (fun t r d m M hc hcut => cutR_of_cutF hp t r d m M hc hcut) rest _ _ _ _ _ hrule
  refine hst x rest hL hjs ?_
  obtain ⟨kd, Q⟩ := x
  have e : holesT 7 [((0 : ℕ), Q)] = 7 - 1 - Q.length := by
    rw [PS.holesT_cons, PS.holesT_nil]; rfl
  have hr := ruleK_codeC (P := P) (s := s) (hi := hi) hlow (code := codeR rl A R C) (fN := potN a b h) (fS := potS a b h)
    (cut := cutR rl A R C) (by
      intro t r d hne
      by_contra hd
      apply hne
      have e : Nat.blt d C = false := by rw [Bool.eq_false_iff]; simp [Nat.blt_eq]; omega
      unfold codeR
      rw [e, Bool.and_false, Bool.cond_false]) rest [(0, Q)] 0 0 (isSeq_first hL) (by simp) (by simp)
  rw [e] at hr
  exact hr hrule'

end Stmt

end Auto
end SuperpermLowerBounds
