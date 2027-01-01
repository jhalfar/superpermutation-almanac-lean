import Walk

/-! The three searches: stretches in the rest, going on to the right, going on to the left. -/
namespace N7
open SuperpermLowerBounds Hunter PreimageChain IntervalBound
set_option exponentiation.threshold 40000
set_option linter.deprecated false

theorem pk_bit {W m : Nat} {f : Nat → Nat} (h : ∀ i < m, f i < 2^W) {k e : Nat} (hk : k < m) (he : e < W) :
    (pk W m f).testBit (W*k+e) = (f k).testBit e := by
  have d := dig_pk h hk
  rw [← d, dig, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp [he, Nat.add_comm]

theorem pk_zero (m : Nat) : pk 769 m (fun _ => 0) = 0 := by
  have := pk_mul (W := 769) (m := m) 0 (fun _ => 0)
  simpa using this

theorem code_u {s : State} (h : s.Fits) : Nat.land (Nat.shiftRight s.code 28) 1048575 = s.u := by
  change (s.code >>> 28) &&& (2^20-1) = s.u
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  have := h.u; have := h.y
  unfold State.code
  norm_num at *
  omega

theorem rep6 (m : Nat) : m * 17043521 = pk 6 5 (fun _ => m) := by
  simp only [pk]; ring

/-- masks made of five equal groups of six bits and a top bit -/
theorem group_bit {m t k e : Nat} (hm : m < 2^6) (hk : k < 5) (he : e < 6) :
    (m * 17043521 + 2^30 * t).testBit (6*k+e) = m.testBit e := by
  have lt : m * 17043521 < 2^30 := by norm_num at hm ⊢; omega
  rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ lt, if_pos (by omega), rep6]
  exact pk_bit (fun _ _ => hm) hk he
theorem group_top {m t : Nat} (hm : m < 2^6) : (m * 17043521 + 2^30 * t).testBit 30 = t.testBit 0 := by
  have lt : m * 17043521 < 2^30 := by norm_num at hm ⊢; omega
  rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ lt, if_neg (by omega)]

def ruleN (PR kap G : Nat) : Rule := ⟨PR,kap,G,fun _ => 0,fun _ => 0,fun u _ => decide (u = 0),fun _ => true⟩
def ruleR (PR kap G b T : Nat) : Rule :=
  ⟨PR,kap,G,fun _ => 50,fun e => b*(5-e),fun u e => decide (b*(5-e) < u+50 ∧ u+50 < 2^20),fun u => decide (T ≤ u)⟩
def ruleL (PR kap G b : Nat) : Rule :=
  ⟨PR,kap,G,fun e => b*(5-e),fun _ => 50,fun v e => decide (50 ≤ v+b*(5-e) ∧ v+b*(5-e) < 2^20),fun _ => true⟩

theorem filtN (PR kap G : Nat) : FiltOK (ruleN PR kap G) fN := ⟨fun _ _ _ _ _ _ _ h _ => h, fun _ _ _ h _ => h, fun _ _ h => h⟩

theorem and_le31 {p a : Nat} (h : p < 2^31) : Nat.land p a < 2^31 := lt_of_le_of_lt Nat.and_le_left h

theorem filtR (PR kap G : Nat) {b T : Nat} (hb : 0 < b) : FiltOK (ruleR PR kap G b T) (fR b T) := by
  have form : ∀ s : State, s.Fits → ∀ p, fR b T p s.code =
      p &&& ((64 - 2^(5 - (s.u+49)/b)) * 17043521 + 2^30 * (1 - (T - s.u))) := by
    intro s h p
    unfold fR
    rw [ev_eq, code_u h, Nat.mul_comm (2^30)]
    try rfl
  have small : ∀ i, 64 - 2^(5-i) < 2^6 := fun i => by
    have : 0 < 2^(5-i) := by positivity
    norm_num
  refine ⟨?_,?_,fun p S h => by unfold fR; rw [ev_eq]; exact and_le31 h⟩
  · intro s h p k e hk he bit al
    rw [form s h, Nat.testBit_and, bit, Bool.true_and, group_bit (small _) hk he]
    have al := (of_decide_eq_true al).1
    have q : 5 - e ≤ (s.u+49)/b := (Nat.le_div_iff_mul_le hb).mpr (by rw [Nat.mul_comm]; omega)
    have fin : ∀ i < 6, ∀ e < 6, i ≤ e → (64 - 2^i).testBit e = true := by decide
    exact fin _ (by omega) e he (by omega)
  · intro s h p bit f
    rw [form s h, Nat.testBit_and, bit, Bool.true_and, group_top (small _)]
    have f : T ≤ s.u := of_decide_eq_true f
    rw [Nat.sub_eq_zero_of_le f]
    decide

theorem filtL (PR kap G : Nat) {b : Nat} (hb : 0 < b) : FiltOK (ruleL PR kap G b) (fL b) := by
  have form : ∀ s : State, s.Fits → ∀ p, fL b p s.code =
      p &&& ((2^(6 - (50 + (b-1) - s.u)/b) - 1) * 17043521 + 2^30 * 1) := by
    intro s h p
    unfold fL
    rw [ev_eq, code_u h]
    rfl
  have small : ∀ i, 2^(6-i) - 1 < 2^6 := fun i => by
    have : 2^(6-i) ≤ 2^6 := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at this ⊢; omega
  refine ⟨?_,?_,fun p S h => by unfold fL; rw [ev_eq]; exact and_le31 h⟩
  · intro s h p k e hk he bit al
    rw [form s h, Nat.testBit_and, bit, Bool.true_and, group_bit (small _) hk he]
    have al := (of_decide_eq_true al).1
    have q : (50 + (b-1) - s.u)/b < 6 - e := by
      apply (Nat.div_lt_iff_lt_mul hb).mpr
      have : (6-e)*b = b*(5-e) + b := by
        obtain ⟨c,hc⟩ : ∃ c, 5 - e = c := ⟨_,rfl⟩
        rw [hc, show 6 - e = c + 1 by omega]; ring
      omega
    have fin : ∀ i < 7, ∀ e < 6, e < i → (2^i - 1).testBit e = true := by decide
    generalize (50 + (b-1) - s.u)/b = X at *
    exact fin (6-X) (by omega) e he (by omega)
  · intro s h p bit _
    rw [form s h, Nat.testBit_and, bit, Bool.true_and, group_top (small _)]
    decide

theorem setN {PR kap G : Nat} (hk : kap ≤ 4000) (hG : G ≤ 4000) : Setup trF NF (ruleN PR kap G) 0 0 fN where
  ok := tabF
  mv := ⟨by simpa [ruleN] using (pk_zero 30).symm, by simpa [ruleN] using (pk_zero 30).symm, fun _ _ => by simp [ruleN]⟩
  kap := hk
  G := hG
  ha _ _ := by simp [ruleN]
  filt := filtN _ _ _
  safe u e _ h := by
    have : u = 0 := of_decide_eq_true h
    subst this
    simp [ruleN]

theorem ups (b : Nat) : Nat.mul b cE = pk 769 30 (fun _ => b * 2^28) := by
  rw [cE_eq]; exact (pk_mul b _).symm
theorem dns (b : Nat) : Nat.mul b cH = pk 769 30 (fun i => b * (5 - i%6) * 2^28) := by
  rw [cH_eq]
  refine (pk_mul b _).symm.trans (pk_congr fun i _ => ?_)
  ring

theorem setR {PR kap G b T : Nat} (hk : kap ≤ 4000) (hG : G ≤ 4000) (h0 : 0 < b) (hb : b ≤ 1000) :
    Setup trF NF (ruleR PR kap G b T) (Nat.mul 50 cE) (Nat.mul b cH) (fR b T) where
  ok := tabF
  mv := ⟨ups 50, dns b, fun e _ => by
    have : b*(5-e) ≤ 1000*5 := Nat.mul_le_mul hb (by omega)
    simp only [ruleR]; norm_num; omega⟩
  kap := hk
  G := hG
  ha _ _ := by simp [ruleR]
  filt := filtR _ _ _ h0
  safe u e _ h := by
    have := of_decide_eq_true h
    simp only [ruleR]
    omega

theorem setL {PR kap G b : Nat} (hk : kap ≤ 4000) (hG : G ≤ 4000) (h0 : 0 < b) (hb : b ≤ 1000) :
    Setup trB NB (ruleL PR kap G b) (Nat.mul b cH) (Nat.mul 50 cE) (fL b) where
  ok := tabB
  mv := ⟨dns b, ups 50, fun e _ => by simp only [ruleL]; norm_num⟩
  kap := hk
  G := hG
  ha e _ := by
    have : b*(5-e) ≤ 1000*5 := Nat.mul_le_mul hb (by omega)
    simp only [ruleL]; norm_num; omega
  filt := filtL _ _ _ h0
  safe u e _ h := by
    have := of_decide_eq_true h
    simp only [ruleL]
    omega

end N7
