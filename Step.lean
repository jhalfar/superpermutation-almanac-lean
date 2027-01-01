import Search

/-! One step of the search in `Raw`, and the whole search. -/
namespace N7
set_option exponentiation.threshold 40000
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
attribute [local irreducible] pk

theorem aux1 {T X Y : Nat} (h : X < T) : T + X - Y < T * Nat.succ 1 := by omega
theorem aux2 {T X Y : Nat} (h : X < T) (g : Y ≤ X) : (T + X - Y) / T = 1 := by
  apply Nat.div_eq_of_lt_le <;> omega
theorem top_lt (G : Nat) : (8190 - G) * 2^13 < 2^768 := by
  have b : (2:Nat)^30 ≤ 2^768 := Nat.pow_le_pow_right (by decide) (by decide)
  norm_num at b ⊢; omega
theorem add_or (a : Nat) : ∀ b, a &&& b = 0 → a + b = a ||| b := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b h
    by_cases z : a = 0
    · subst z; simp
    have i := ih (a/2) (by omega) (b/2) (by rw [← Nat.and_div_two, h])
    have p : (a &&& b) % 2 = 0 := by rw [h]
    rw [← Nat.or_div_two] at i
    have t0 := Nat.or_mod_two_eq_one (a := a) (b := b)
    have t1 := Nat.and_mod_two_eq_one (a := a) (b := b)
    omega

section step
variable {tr : T} {N : Net} (ok : Tab tr N) {r : Rule} {P D : Nat} (mv : Moves P D r.kap r.a r.d)
  (hk : r.kap ≤ 4000) (hG : r.G ≤ 4000)
include ok hk hG

theorem pat_form {s : State} (h : s.Fits) :
    pat (xM tr s.y) (xC tr r.PR (cC r.kap r.G) s.y) s.code = pk 1 31 (fun i =>
      (2^768 + (if i < 30 then 8190 - r.kap + ps r.PR (N.bl (N.sc s.y (i/6))) (i%6) else 8190 - r.G) * 2^13 -
        ((s.used &&& (if i < 30 then mk (N.bl (N.sc s.y (i/6))) (i%6) else 0)) * 2^48 + (8191 - s.z) * 2^13)) / 2^768) := by
  have ps' := fun (x i : Nat) => ps_le r.PR (N.bl x) (i%6)
  rw [pat_eq (State.code_lt h) (m := fun i => (if i < 30 then mk (N.bl (N.sc s.y (i/6))) (i%6) else 0) * 2^48 + 16383 * 2^13)
    (c := fun i => (if i < 30 then 8190 - r.kap + ps r.PR (N.bl (N.sc s.y (i/6))) (i%6) else 8190 - r.G) * 2^13)
    (by
      intro i hi
      have e : (2:Nat)^768 = 2^720 * 2^48 := by rw [← Nat.pow_add]
      try dsimp only
      split
      · have := mk_lt (bl := N.bl (N.sc s.y (i/6))) (e := i%6) (fun j hj => ok.bl_lt _ (ok.sc_lt _ h.y _ (by omega)) j (by omega))
        rw [e]; norm_num at *; omega
      · rw [e]; norm_num)
    (by
      intro i hi
      have b : (2:Nat)^30 ≤ 2^768 := Nat.pow_le_pow_right (by decide) (by decide)
      have := ps' (N.sc s.y (i/6)) i
      try dsimp only
      split <;> · norm_num at b ⊢; omega)
    _ _ (xM_eq ok h.y) (xC_eq ok h.y r.PR r.kap r.G)]
  apply pk_congr
  intro i hi
  rw [State.code, split_low _ _ _ (by omega) (by have := h.y; omega) _ _ h.u]

theorem sum_lt (x e : Nat) (he : e < 6) : (8190 - r.kap + ps r.PR (N.bl x) e) * 2^13 < 2^768 := by
  have b : (2:Nat)^30 ≤ 2^768 := Nat.pow_le_pow_right (by decide) (by decide)
  have := ps_le r.PR (N.bl x) e
  norm_num at b ⊢; omega

theorem pat_le {s : State} (h : s.Fits) :
    ∀ i < 31, (2^768 + (if i < 30 then 8190 - r.kap + ps r.PR (N.bl (N.sc s.y (i/6))) (i%6) else 8190 - r.G) * 2^13 -
        ((s.used &&& (if i < 30 then mk (N.bl (N.sc s.y (i/6))) (i%6) else 0)) * 2^48 + (8191 - s.z) * 2^13)) / 2^768 ≤ 1 := by
  intro i _
  apply Nat.le_of_lt_succ
  apply Nat.div_lt_of_lt_mul
  split
  · exact aux1 (sum_lt ok hk hG (N.sc s.y (i/6)) (i%6) (by omega))
  · exact aux1 (top_lt r.G)

theorem pat_lt {s : State} (h : s.Fits) : pat (xM tr s.y) (xC tr r.PR (cC r.kap r.G) s.y) s.code < 2^31 := by
  rw [pat_form ok hk hG h]
  have := pk_lt (W := 1) (m := 31) (fun i hi => Nat.lt_succ_of_le (pat_le ok hk hG h i hi))
  simpa using this

theorem pat_row {s : State} (h : s.Fits) {k e : Nat} (h5 : k < 5) (h6 : e < 6)
    (free : s.used &&& mk (N.bl (N.sc s.y k)) e = 0) (big : r.kap < s.z + ps r.PR (N.bl (N.sc s.y k)) e) :
    (pat (xM tr s.y) (xC tr r.PR (cC r.kap r.G) s.y) s.code).testBit (6*k+e) = true := by
  rw [pat_form ok hk hG h, bit_pk _ (pat_le ok hk hG h) (by omega), decide_eq_true_eq]
  rw [if_pos (by omega), if_pos (by omega), show (6*k+e)/6 = k by omega, show (6*k+e)%6 = e by omega, free, Nat.zero_mul, Nat.zero_add]
  have a := sum_lt ok hk hG (N.sc s.y k) e h6
  have z := h.z
  have c : (8191 - s.z) * 2^13 ≤ (8190 - r.kap + ps r.PR (N.bl (N.sc s.y k)) e) * 2^13 := Nat.mul_le_mul_right _ (by omega)
  exact aux2 ‹_ < 2^768› c

theorem pat_top {s : State} (h : s.Fits) (big : r.G < s.z) :
    (pat (xM tr s.y) (xC tr r.PR (cC r.kap r.G) s.y) s.code).testBit 30 = true := by
  rw [pat_form ok hk hG h, bit_pk _ (pat_le ok hk hG h) (by omega), decide_eq_true_eq]
  rw [if_neg (by omega), if_neg (by omega), Nat.and_zero, Nat.zero_mul, Nat.zero_add]
  have z := h.z
  have b := top_lt r.G
  have c : (8191 - s.z) * 2^13 ≤ (8190 - r.G) * 2^13 := Nat.mul_le_mul_right _ (by omega)
  exact aux2 ‹_ < 2^768› c

omit hk hG in
theorem child_eq (K S i : Nat) : child K S (2^i) = S + dig 769 K i := by
  have p : Nat.pow (2^i) 769 = 2^(769*i) := by change (2^i)^769 = _; rw [← Nat.pow_mul, Nat.mul_comm]
  have o : ∀ c : Nat, c = 2^769-1 → Nat.add S (Nat.div (Nat.land K (Nat.mul (2^(769*i)) c)) (2^(769*i))) =
      S + (K &&& (2^(769*i) * (2^769-1))) / 2^(769*i) := by rintro c rfl; rfl
  unfold child
  rw [p, ← cut_dig]
  exact o _ (by norm_num)

include mv
theorem lane_small {y : Nat} (hy : y < 5040) (ha : ∀ e < 6, r.a e < 2^19) : ∀ i < 31, (if i < 30 then
      (mk (N.bl (N.sc y (i/6))) (i%6) * 2^48 + N.ls (N.sc y (i/6)) (i%6) + r.kap * 2^13 + r.a (i%6) * 2^28) -
        (ps r.PR (N.bl (N.sc y (i/6))) (i%6) * 2^13 + y + r.d (i%6) * 2^28) else 8192 - y) < 2^769 := by
  intro i hi
  split
  · have hj := ok.sc_lt y hy (i/6) (by omega)
    have m := mk_lt (bl := N.bl (N.sc y (i/6))) (e := i%6) (fun j h => ok.bl_lt _ hj j (by omega))
    have l := ok.ls_lt _ hj (i%6) (by omega)
    have q := ha (i%6) (by omega)
    have e : (2:Nat)^769 = 2 * (2^720 * 2^48) := by rw [← Nat.pow_add, ← Nat.pow_succ']
    rw [e]
    norm_num at *
    omega
  · have : (2:Nat)^13 ≤ 2^769 := Nat.pow_le_pow_right (by decide) (by decide)
    norm_num at this ⊢
    omega

theorem child_top {s : State} (h : s.Fits) (ha : ∀ e < 6, r.a e < 2^19) :
    child (xK tr r.PR (cP r.kap P) D s.y) s.code (2^30) % 8192 = 0 := by
  rw [child_eq ok, xK_eq ok h.y r.PR mv, dig_pk (lane_small ok mv hk hG h.y ha) (by decide), if_neg (by decide)]
  have := h.y
  unfold State.code
  norm_num
  omega

theorem child_row {s : State} (h : s.Fits) (ha : ∀ e < 6, r.a e < 2^19) {k e : Nat} (h5 : k < 5) (h6 : e < 6)
    (al : Allowed N r s k e) (safe : r.d e ≤ s.u + r.a e) :
    child (xK tr r.PR (cP r.kap P) D s.y) s.code (2^(6*k+e)) = (nextS N r s k e).code := by
  rw [child_eq ok, xK_eq ok h.y r.PR mv, dig_pk (lane_small ok mv hk hG h.y ha) (by omega), if_pos (by omega),
    show (6*k+e)/6 = k by omega, show (6*k+e)%6 = e by omega]
  obtain ⟨hf,big,small,hal⟩ := al
  have z := h.z
  have m := mk_pos (N.bl (N.sc s.y k)) e
  have p := ps_le r.PR (N.bl (N.sc s.y k)) e
  have d := mv.lt e h6
  have y := h.y
  unfold nextS State.code
  dsimp only
  generalize mk (N.bl (N.sc s.y k)) e = M at *
  generalize ps r.PR (N.bl (N.sc s.y k)) e = Q at *
  norm_num at *
  omega

theorem next_fits {s : State} (h : s.Fits) {k e : Nat} (h5 : k < 5) (h6 : e < 6)
    (al : Allowed N r s k e) (safe : s.u + r.a e < 2^20) : (nextS N r s k e).Fits := by
  have hj := ok.sc_lt s.y h.y k h5
  obtain ⟨free,hb,small,hal⟩ := al
  refine ⟨?_,?_,?_,ok.ls_lt _ hj e h6⟩
  · unfold nextS
    dsimp only
    rw [add_or _ _ free]
    exact Nat.or_lt_two_pow h.used (mk_lt (fun j hj' => ok.bl_lt _ hj j (by omega)))
  · unfold nextS; dsimp only; omega
  · unfold nextS; dsimp only; omega

end step

end N7
