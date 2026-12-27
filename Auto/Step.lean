import Auto.Sound

/-!
# One label, and cutting, with links of weight 4

`KidsK` is what is asked of the six states that follow by a link of one kind: either no link of this kind is possible at the
label (`noK`), or the six labels behind it are sound with potentials rounded to `m'`, `M'`. A state asks the light
successors, the heavy ones, or both (`stepL'`, `stepH`, `stepB`); `deadG` is a label behind which only dead rows follow.
-/

namespace SuperpermLowerBounds
namespace Auto

open S (PermW)
open PS (TRow encB)
open KS (fK RuleK)
open Cert

section Rule

variable {code : ℕ → ℕ → ℕ → ℕ} {fN fS : ℕ → ℕ → ℕ → ℤ} {cut : ℕ → ℕ → ℕ → ℤ → ℤ → Bool}

/-- What is asked of the six states behind a link of kind `kd`. -/
def KidsK (code : ℕ → ℕ → ℕ → ℕ) (fN fS : ℕ → ℕ → ℕ → ℤ) (cut : ℕ → ℕ → ℕ → ℤ → ℤ → Bool)
    (kd mk t r d : ℕ) (m M : ℤ) (f : ℕ → N) : Prop :=
  noK code (fK fN fS kd) cut kd t r d m M = true ∨ ∃ m' M', min m (fK fN fS kd t r d) ≤ m' ∧ max M (fK fN fS kd t r d) ≤ M' ∧
    ∀ j, j < 6 → Kid code fN fS cut mk j (t + kd) (r + 1) (d + (5 - j)) m' M' (f j)

theorem kids_le (hc : CutMono cut) {kd mk t r d : ℕ} {m M : ℤ} {f : ℕ → N} (h : KidsK code fN fS cut kd mk t r d m M f) :
    noK code (fK fN fS kd) cut kd t r d m M = true ∨ ∀ j, j < 6 → Kid code fN fS cut mk j (t + kd) (r + 1) (d + (5 - j))
      (min m (fK fN fS kd t r d)) (max M (fK fN fS kd t r d)) (f j) := by
  rcases h with h | ⟨m', M', h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr fun j hj => (h3 j hj).le hc h1 h2

theorem part_lightK (F : WFacts) (hc : CutMono cut) {t r d mk : ℕ} {m M : ℤ} {T : ℕ → W L6} (hT : TOK leafL T mk)
    {c0 c1 c2 c3 c4 c5 : N} (h : KidsK code fN fS cut 0 mk t r d m M (pick c0 c1 c2 c3 c4 c5)) :
    Part code fN fS cut 0 t r d m M (St T c0 c1 c2 c3 c4 c5) := by
  rcases kids_le hc h with h | h
  · exact part_noK h
  · exact part_light F hT h

theorem part_heavyK (F : WFacts) (hc : CutMono cut) {t r d mk : ℕ} {m M : ℤ} {T : ℕ → W L6} (hT : TOK leafH T mk)
    {c0 c1 c2 c3 c4 c5 : N} (h : KidsK code fN fS cut 1 mk t r d m M (pick c0 c1 c2 c3 c4 c5)) :
    Part code fN fS cut 1 t r d m M (St T c0 c1 c2 c3 c4 c5) := by
  rcases kids_le hc h with h | h
  · exact part_noK h
  · exact part_heavy F hT h

/-- With the mask `0` no row of this kind follows. -/
theorem part_none (hc : CutMono cut) {kd t r d : ℕ} {m M : ℤ} {f : ℕ → N} (h : KidsK code fN fS cut kd 0 t r d m M f)
    (a : N) : Part code fN fS cut kd t r d m M a := by
  rcases kids_le hc h with h | h
  · exact part_noK h
  · intro last used B Q rest hh hr
    exfalso
    obtain ⟨hlast, hused, hB, hcont, hjs⟩ := hh
    cases Q with
    | nil => exact hcont.elim
    | cons v R =>
      obtain ⟨hR, hperm, hlink, hdoor, hnew, hpw, hcont'⟩ := hcont
      simp only [RuleK] at hr
      obtain ⟨-, -, -, hr'⟩ := hr
      rw [show 7 - 1 - (v :: R).length = 5 - R.length from by simp only [List.length_cons]; omega] at hr'
      have hused' : ∀ u ∈ used ++ v :: R, PermW 7 u := by
        intro u hu
        rcases List.mem_append.mp hu with h | h
        · exact hused u h
        · exact hperm u h
      have := (kid_bit (h R.length (by omega)) hused' (hperm _ (List.getLast_mem (List.cons_ne_nil v R))) hcont' hjs.2 hr').1
      simp at this

/-- A state for both kinds. -/
theorem stepB (F : WFacts) (hc : CutMono cut) {t r d mk mk' : ℕ} {m M : ℤ} {T T' : ℕ → W L6} (hT : TOK leafL T mk)
    (hT' : TOK leafH T' mk') {c0 c1 c2 c3 c4 c5 e0 e1 e2 e3 e4 e5 : N} (h : Nat.beq (code t r d) 1 = false)
    (h0 : KidsK code fN fS cut 0 mk t r d m M (pick c0 c1 c2 c3 c4 c5))
    (h1 : KidsK code fN fS cut 1 mk' t r d m M (pick e0 e1 e2 e3 e4 e5)) :
    Snd code fN fS cut t r d m M (fun q B => and' (St T c0 c1 c2 c3 c4 c5 q B) (St T' e0 e1 e2 e3 e4 e5 q B)) :=
  snd_both h (part_lightK F hc hT h0) (part_heavyK F hc hT' h1)

theorem snd_of_dead_right {t r d : ℕ} {m M : ℤ} {a : N}
    (h : Snd code fN fS cut t r d m M (fun q B => and' (a q B) (dead q B))) : Snd code fN fS cut t r d m M a := by
  intro last used B rest hh hr
  have h := h last used B rest hh hr
  cases ha : a (encB 7 last) B
  · rfl
  · simp [ha, dead, and'] at h

theorem snd_of_dead_left {t r d : ℕ} {m M : ℤ} {a : N}
    (h : Snd code fN fS cut t r d m M (fun q B => and' (dead q B) (a q B))) : Snd code fN fS cut t r d m M a := by
  intro last used B rest hh hr
  have h := h last used B rest hh hr
  cases ha : a (encB 7 last) B
  · rfl
  · simp [ha, dead, and'] at h

/-- A state for the light successors; no row follows by a heavy link. -/
theorem stepL' (F : WFacts) (hc : CutMono cut) {t r d mk : ℕ} {m M : ℤ} {T : ℕ → W L6} (hT : TOK leafL T mk)
    {c0 c1 c2 c3 c4 c5 : N} {f : ℕ → N} (h : Nat.beq (code t r d) 1 = false)
    (h0 : KidsK code fN fS cut 0 mk t r d m M (pick c0 c1 c2 c3 c4 c5)) (h1 : KidsK code fN fS cut 1 0 t r d m M f) :
    Snd code fN fS cut t r d m M (St T c0 c1 c2 c3 c4 c5) :=
  snd_of_dead_right (snd_both h (part_lightK F hc hT h0) (part_none hc h1 dead))

/-- A state for the heavy successors; no row follows by a light link. -/
theorem stepH (F : WFacts) (hc : CutMono cut) {t r d mk : ℕ} {m M : ℤ} {T : ℕ → W L6} (hT : TOK leafH T mk)
    {c0 c1 c2 c3 c4 c5 : N} {f : ℕ → N} (h : Nat.beq (code t r d) 1 = false)
    (h0 : KidsK code fN fS cut 0 0 t r d m M f) (h1 : KidsK code fN fS cut 1 mk t r d m M (pick c0 c1 c2 c3 c4 c5)) :
    Snd code fN fS cut t r d m M (St T c0 c1 c2 c3 c4 c5) :=
  snd_of_dead_left (snd_both h (part_none hc h0 dead) (part_heavyK F hc hT h1))

/-- Only dead rows follow. -/
theorem deadG (hc : CutMono cut) {t r d : ℕ} {m M : ℤ} {f g : ℕ → N} (h : Nat.beq (code t r d) 1 = false)
    (h0 : KidsK code fN fS cut 0 0 t r d m M f) (h1 : KidsK code fN fS cut 1 0 t r d m M g) :
    Snd code fN fS cut t r d m M dead :=
  snd_of_dead_right (snd_both h (part_none hc h0 dead) (part_none hc h1 dead))

/-- The six conditions one by one. -/
theorem kidsK6 {kd mk t r d : ℕ} {m M : ℤ} (m' M' : ℤ) {c0 c1 c2 c3 c4 c5 : N}
    (h : (decide (min m (fK fN fS kd t r d) ≤ m') && decide (max M (fK fN fS kd t r d) ≤ M')) = true)
    (h0 : Kid code fN fS cut mk 0 (t + kd) (r + 1) (d + 5) m' M' c0)
    (h1 : Kid code fN fS cut mk 1 (t + kd) (r + 1) (d + 4) m' M' c1)
    (h2 : Kid code fN fS cut mk 2 (t + kd) (r + 1) (d + 3) m' M' c2)
    (h3 : Kid code fN fS cut mk 3 (t + kd) (r + 1) (d + 2) m' M' c3)
    (h4 : Kid code fN fS cut mk 4 (t + kd) (r + 1) (d + 1) m' M' c4)
    (h5 : Kid code fN fS cut mk 5 (t + kd) (r + 1) d m' M' c5) :
    KidsK code fN fS cut kd mk t r d m M (pick c0 c1 c2 c3 c4 c5) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact Or.inr ⟨m', M', h.1, h.2, kids6 (P := fun j c => Kid code fN fS cut mk j (t + kd) (r + 1) (d + (5 - j)) m' M' c)
    h0 h1 h2 h3 h4 h5⟩

end Rule

/-! ### Cutting -/

/-- `nodeS` for the heavy successors. -/
theorem nodeH (f : N) (T : ℕ → W L6) (mk : ℕ) (hT : TOK leafH T mk) (c0 c1 c2 c3 c4 c5 : N)
    (hf : f = fun q B => @W.rec L6 (fun x => Bool) (fun g => g c0 c1 c2 c3 c4 c5 B) (T q)) (q B : ℕ)
    (L : List (ℕ × ℕ × ℕ)) (hq : Nat.blt q 5040 = true)
    (hL : succK B true (wrecT q % 1024) mk 24 (wrecT q / 1024 / 2 ^ 828) = L) (h : AllK (pick c0 c1 c2 c3 c4 c5) L) :
    f q B = true := by
  subst hf
  show @W.rec L6 (fun _ => Bool) (fun g => g c0 c1 c2 c3 c4 c5 B) (T q) = true
  rw [hT q (by simpa [Nat.blt_eq] using hq)]
  exact succS_of_calls _ B true _ mk 24 _ (by rw [hL]; exact allK_spec h)

/-- A state for both kinds answers `true` if both parts do. -/
theorem nodeB (f a b : N) (hf : f = fun q B => and' (a q B) (b q B)) (q B : ℕ) (ha : a q B = true) (hb : b q B = true) :
    f q B = true := by subst hf; exact and'_true ha hb

end Auto
end SuperpermLowerBounds
