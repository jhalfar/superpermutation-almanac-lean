import Facts
import Rows7
import LowerBounds.SBridgeRelabel

/-! The tables are the rows of the 5,040 permutations. -/
namespace N7
open SuperpermLowerBounds Hunter PreimageChain IntervalBound
set_option exponentiation.threshold 40000
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

theorem digs_eq {α : Type} (x : Nat) (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → α) :
    digs x f = f (dg x 0) (dg x 1) (dg x 2) (dg x 3) (dg x 4) (dg x 5) (dg x 6) := by simp only [digs, ev_eq]

theorem and_t {a b : Bool} : and a b = true ↔ a = true ∧ b = true := Bool.and_eq_true_iff
theorem or_t {a b : Bool} : or a b = true ↔ a = true ∨ b = true := by cases a <;> simp
theorem beq_t {a b : Nat} : Nat.beq a b = true ↔ a = b := ⟨Nat.eq_of_beq_eq_true, fun h => by subst h; exact Nat.beq_refl _⟩
theorem ble_t {a b : Nat} : Nat.ble a b = true ↔ a ≤ b := by rw [Nat.ble_eq]

theorem dg_def (x i : Nat) : dg x i = cw x / 8^(6-i) % 8 := rfl
theorem dg_lt (x i : Nat) : dg x i < 8 := Nat.mod_lt _ (by decide)

/-- the word number `x` -/
noncomputable def Dg (x : Nat) : List ℕ := [dg x 0, dg x 1, dg x 2, dg x 3, dg x 4, dg x 5, dg x 6]

theorem is_ok {y a b c d e f g : Nat} (h : is y a b c d e f g = true) (ha : a < 8) (hb : b < 8) (hc : c < 8) (hd : d < 8)
    (he : e < 8) (hf : f < 8) (hg : g < 8) : Dg y = [a,b,c,d,e,f,g] := by
  have h := beq_t.mp h
  have e' : e7 a b c d e f g = 8*(8*(8*(8*(8*(8*a+b)+c)+d)+e)+f)+g := rfl
  rw [e'] at h
  unfold Dg
  simp only [dg_def, h]
  norm_num
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

theorem cw_Dg {x y : Nat} (hx : cw x < 2097152) (hy : cw y < 2097152) (h : Dg x = Dg y) : cw x = cw y := by
  unfold Dg at h
  simp only [dg_def, List.cons.injEq, and_true] at h
  norm_num at h
  omega

theorem cw_lt (x : Nat) : cw x < 2097152 := by
  have : cw x ≤ 2097151 := by change Nat.land _ 2097151 ≤ _; exact Nat.and_le_right
  omega

theorem word_ok {x : Nat} (hx : x < 5040) : IsPermWord 7 (Dg x) := by
  have h := (and_t.mp (tP x hx)).1
  rw [digs_eq] at h
  have h := beq_t.mp h
  have sub : Finset.Icc 1 7 ⊆ (Dg x).toFinset := by
    intro j hj
    have hj := Finset.mem_Icc.mp hj
    have t : (254:Nat).testBit j = true := by
      obtain ⟨a,b⟩ := hj
      interval_cases j <;> decide
    rw [← h] at t
    unfold bit7 at t
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at t
    simp only [Dg, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    omega
  have l : (Dg x).toFinset.card ≤ 7 := (Dg x).toFinset_card_le
  have e : Finset.Icc 1 7 = (Dg x).toFinset := Finset.eq_of_subset_of_card_le sub (by simpa using l)
  refine ⟨?_,e.symm⟩
  have c : (Dg x).toFinset.card = (Dg x).length := by rw [← e]; rfl
  rw [List.card_toFinset] at c
  exact List.dedup_eq_self.mp ((List.dedup_sublist _).eq_of_length c)

theorem cw_mono {x y : Nat} (hy : y < 5040) (h : x < y) : cw x < cw y := by
  induction y with
  | zero => omega
  | succ y ih =>
    have s := (and_t.mp (tP y (by omega))).2
    rcases or_t.mp s with s|s
    · have := beq_t.mp s; omega
    · have s := ble_t.mp s
      by_cases e : x = y
      · subst e; exact s
      · have := ih (by omega) (by omega)
        exact lt_trans this s

noncomputable def ver (x : Fin 5040) : Vtx 7 := ⟨Dg x, word_ok x.2⟩

theorem ver_inj : Function.Injective ver := by
  intro x y h
  have h := cw_Dg (cw_lt _) (cw_lt _) (congrArg Subtype.val h)
  apply Fin.ext
  rcases lt_trichotomy x.1 y.1 with a|a|a
  · have := cw_mono y.2 a; omega
  · exact a
  · have := cw_mono x.2 a; omega

theorem ver_bij : Function.Bijective ver := by
  refine (Fintype.bijective_iff_injective_and_card ver).mpr ⟨ver_inj,?_⟩
  rw [Hunter.ProofsRecursion.card_Vtx, Fintype.card_fin]
  decide

/-- number of a vertex -/
noncomputable def ix (v : Vtx 7) : Nat := ((Equiv.ofBijective ver ver_bij).symm v).1

theorem ix_lt (v : Vtx 7) : ix v < 5040 := ((Equiv.ofBijective ver ver_bij).symm v).2
theorem ix_val (v : Vtx 7) : Dg (ix v) = v.val :=
  congrArg Subtype.val ((Equiv.ofBijective ver ver_bij).apply_symm_apply v)
theorem ix_eq {x : Nat} (hx : x < 5040) {v : Vtx 7} (h : Dg x = v.val) : ix v = x := by
  have a : ver ⟨x,hx⟩ = v := Subtype.ext h
  unfold ix
  rw [← a]
  exact congrArg Fin.val ((Equiv.ofBijective ver ver_bij).symm_apply_apply ⟨x,hx⟩)

theorem tab_of {tr : T} (h : ∀ x < 5040, chkR tr x = true) : Tab tr (netOf tr) := by
  have g := fun x hx => and_t.mp (h x hx)
  refine ⟨fun x hx => beq_t.mp (g x hx).1, ?_, ?_, ?_⟩
  · intro x hx i hi
    exact ble_t.mp (and_t.mp (all_ok (and_t.mp (g x hx).2).1 i hi)).1
  · intro x hx i hi
    exact ble_t.mp (and_t.mp (all_ok (and_t.mp (g x hx).2).1 i hi)).2
  · intro x hx i hi
    exact ble_t.mp (all_ok (and_t.mp (g x hx).2).2 i hi)

theorem tabF : Tab trF NF := tab_of tR
theorem tabB : Tab trB NB := tab_of tRb

/-- number of the block of a vertex -/
noncomputable def cl (v : Vtx 7) : Nat := NF.bl (ix v) 0
theorem cl_lt (v : Vtx 7) : cl v < 720 := tabF.bl_lt _ (ix_lt v) 0 (by decide)

/-- the seven digits of a vertex -/
theorem seven (v : Vtx 7) : v.val = [dg (ix v) 0, dg (ix v) 1, dg (ix v) 2, dg (ix v) 3, dg (ix v) 4, dg (ix v) 5, dg (ix v) 6] :=
  (ix_val v).symm

theorem tau_digits (v : Vtx 7) (i : Nat) : (tau2V^[i] v).val =
    [dg (ix v) 0, dg (ix v) 1, dg (ix v) 2, dg (ix v) 3, dg (ix v) 4, dg (ix v) 5].rotate i ++ [dg (ix v) 6] :=
  tau2V_iterate_val (by decide) v _ _ (seven v) i

theorem lsF (v : Vtx 7) {i : Nat} (hi : i < 6) : NF.ls (ix v) i = ix (tau2V^[i] v) := by
  symm
  apply ix_eq (tabF.ls_lt _ (ix_lt v) i hi)
  rw [tau_digits]
  have h := tF _ (ix_lt v)
  unfold chkF at h
  rw [digs_eq] at h
  have h := (and_t.mp h).1
  simp only [and_t] at h
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
  have l := dg_lt (ix v)
  interval_cases i
  · rw [is_ok h0 (l _) (l _) (l _) (l _) (l _) (l _) (l _)]; rfl
  · rw [is_ok h1 (l _) (l _) (l _) (l _) (l _) (l _) (l _)]; rfl
  · rw [is_ok h2 (l _) (l _) (l _) (l _) (l _) (l _) (l _)]; rfl
  · rw [is_ok h3 (l _) (l _) (l _) (l _) (l _) (l _) (l _)]; rfl
  · rw [is_ok h4 (l _) (l _) (l _) (l _) (l _) (l _) (l _)]; rfl
  · rw [is_ok h5 (l _) (l _) (l _) (l _) (l _) (l _) (l _)]; rfl

theorem blF (v : Vtx 7) {i : Nat} (hi : i < 6) : NF.bl (ix v) i = cl (tau2V^[i] v) := by
  have h := tF _ (ix_lt v)
  unfold chkF at h
  rw [digs_eq] at h
  have h := beq_t.mp (all_ok (and_t.mp (and_t.mp (and_t.mp h).2).2).1 i hi)
  rw [h, lsF v hi]
  rfl

theorem tau_inj : Function.Injective (tau2V : Vtx 7 → Vtx 7) := by
  intro a b h
  have pa := tau2V_period (k:=7) (by decide) a
  have pb := tau2V_period (k:=7) (by decide) b
  rw [show 7-1 = 5+1 by rfl, Function.iterate_succ_apply] at pa pb
  rw [← pa, ← pb, h]

theorem lsB (v : Vtx 7) {i : Nat} (hi : i < 6) : NB.ls (ix (tau2V^[i] v)) i = ix v := by
  set w := tau2V^[i] v with hw
  have key : ∀ u : Vtx 7, tau2V^[i] u = w → u = v := fun u hu => tau_inj.iterate i (hu.trans hw)
  have h := tB _ (ix_lt w)
  unfold chkB at h
  rw [digs_eq] at h
  have h := (and_t.mp h).1
  simp only [and_t] at h
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
  have l := dg_lt (ix w)
  have lt := tabB.ls_lt _ (ix_lt w) i hi
  have goal : ver ⟨_,lt⟩ = v := by
    apply key
    apply Subtype.ext
    rw [seven w]
    interval_cases i
    · have q := is_ok h0 (l _) (l _) (l _) (l _) (l _) (l _) (l _)
      exact (tau2V_iterate_val (by decide) (ver ⟨_,lt⟩) [_,_,_,_,_,_] _ q 0).trans rfl
    · have q := is_ok h1 (l _) (l _) (l _) (l _) (l _) (l _) (l _)
      exact (tau2V_iterate_val (by decide) (ver ⟨_,lt⟩) [_,_,_,_,_,_] _ q 1).trans rfl
    · have q := is_ok h2 (l _) (l _) (l _) (l _) (l _) (l _) (l _)
      exact (tau2V_iterate_val (by decide) (ver ⟨_,lt⟩) [_,_,_,_,_,_] _ q 2).trans rfl
    · have q := is_ok h3 (l _) (l _) (l _) (l _) (l _) (l _) (l _)
      exact (tau2V_iterate_val (by decide) (ver ⟨_,lt⟩) [_,_,_,_,_,_] _ q 3).trans rfl
    · have q := is_ok h4 (l _) (l _) (l _) (l _) (l _) (l _) (l _)
      exact (tau2V_iterate_val (by decide) (ver ⟨_,lt⟩) [_,_,_,_,_,_] _ q 4).trans rfl
    · have q := is_ok h5 (l _) (l _) (l _) (l _) (l _) (l _) (l _)
      exact (tau2V_iterate_val (by decide) (ver ⟨_,lt⟩) [_,_,_,_,_,_] _ q 5).trans rfl
  exact (ix_eq lt (congrArg Subtype.val goal)).symm

theorem blB (x : Nat) (hx : x < 5040) {i : Nat} (hi : i < 6) : NB.bl x i = NF.bl (NB.ls x i) 0 := by
  have h := tB _ hx
  unfold chkB at h
  rw [digs_eq] at h
  exact beq_t.mp (all_ok (and_t.mp (and_t.mp h).2).2 i hi)

/-! ### Links -/
/-- the five words that can follow -/
def completions : List ℕ → List (List ℕ)
  | a :: b :: c :: w =>
    [w ++ [a,c,b], w ++ [b,a,c], w ++ [b,c,a], w ++ [c,a,b], w ++ [c,b,a]]
  | _ => []

theorem five_complete {x y : R}
    (w : edge x y = 3) (dis : apart x.lastEntry y.entry) :
    y.entry.val ∈ completions x.exit.val := by
  obtain ⟨a,b,c,t,e,h⟩ := ew_three_cases (by decide : 3 ≤ 7) w
  have diff : y.entry.val ≠ t ++ [a,b,c] := by
    intro bad
    apply dis
    have link : x.lastEntry.val ~r x.exit.val := ⟨6,rfl⟩
    apply link.trans
    rw [e,bad]
    exact ⟨3,List.rotate_append_length_eq [a,b,c] t⟩
  rw [e,completions]
  simpa using h.resolve_left diff

theorem exit_digits (x : R) : x.exit.val = [dg (ix x.lastEntry) 6, dg (ix x.lastEntry) 0, dg (ix x.lastEntry) 1, dg (ix x.lastEntry) 2,
    dg (ix x.lastEntry) 3, dg (ix x.lastEntry) 4, dg (ix x.lastEntry) 5] := by
  have : x.exit.val = x.lastEntry.val.rotate 6 := rfl
  rw [this, seven x.lastEntry]; rfl

theorem scF {x y : R} (w : edge x y = 3) (dis : apart x.lastEntry y.entry) :
    ∃ j < 5, NF.sc (ix x.lastEntry) j = ix y.entry := by
  have m := five_complete w dis
  rw [exit_digits] at m
  have h := tF _ (ix_lt x.lastEntry)
  unfold chkF at h
  rw [digs_eq] at h
  have h := (and_t.mp (and_t.mp h).2).1
  simp only [and_t] at h
  obtain ⟨h0,h1,h2,h3,h4⟩ := h
  have l := dg_lt (ix x.lastEntry)
  have fin : ∀ j < 5, Dg (NF.sc (ix x.lastEntry) j) = y.entry.val → ∃ j < 5, NF.sc (ix x.lastEntry) j = ix y.entry :=
    fun j hj e => ⟨j,hj,(ix_eq (tabF.sc_lt _ (ix_lt _) j hj) e).symm⟩
  simp only [completions, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with e|e|e|e|e
  · exact fin 1 (by decide) (by rw [e, is_ok h1 (l _) (l _) (l _) (l _) (l _) (l _) (l _)]; rfl)
  · exact fin 0 (by decide) (by rw [e, is_ok h0 (l _) (l _) (l _) (l _) (l _) (l _) (l _)]; rfl)
  · exact fin 2 (by decide) (by rw [e, is_ok h2 (l _) (l _) (l _) (l _) (l _) (l _) (l _)]; rfl)
  · exact fin 3 (by decide) (by rw [e, is_ok h3 (l _) (l _) (l _) (l _) (l _) (l _) (l _)]; rfl)
  · exact fin 4 (by decide) (by rw [e, is_ok h4 (l _) (l _) (l _) (l _) (l _) (l _) (l _)]; rfl)

theorem scB {x y : R} (w : edge y x = 3) (dis : apart y.lastEntry x.entry) :
    ∃ j < 5, NB.sc (ix x.entry) j = ix y.lastEntry := by
  have m := five_complete w dis
  rw [exit_digits] at m
  have h := tB _ (ix_lt x.entry)
  unfold chkB at h
  rw [digs_eq] at h
  have h := (and_t.mp (and_t.mp h).2).1
  simp only [and_t] at h
  obtain ⟨h0,h1,h2,h3,h4⟩ := h
  have l := dg_lt (ix x.entry)
  have fin : ∀ j < 5, Dg (NB.sc (ix x.entry) j) = y.lastEntry.val → ∃ j < 5, NB.sc (ix x.entry) j = ix y.lastEntry :=
    fun j hj e => ⟨j,hj,(ix_eq (tabB.sc_lt _ (ix_lt _) j hj) e).symm⟩
  simp only [completions, List.mem_cons, List.not_mem_nil, or_false] at m
  rw [seven x.entry] at m
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at m
  rcases m with e|e|e|e|e
  · refine fin 1 (by decide) ?_
    rw [is_ok h1 (l _) (l _) (l _) (l _) (l _) (l _) (l _), seven y.lastEntry]; simp [e]
  · refine fin 0 (by decide) ?_
    rw [is_ok h0 (l _) (l _) (l _) (l _) (l _) (l _) (l _), seven y.lastEntry]; simp [e]
  · refine fin 2 (by decide) ?_
    rw [is_ok h2 (l _) (l _) (l _) (l _) (l _) (l _) (l _), seven y.lastEntry]; simp [e]
  · refine fin 3 (by decide) ?_
    rw [is_ok h3 (l _) (l _) (l _) (l _) (l _) (l _) (l _), seven y.lastEntry]; simp [e]
  · refine fin 4 (by decide) ?_
    rw [is_ok h4 (l _) (l _) (l _) (l _) (l _) (l _) (l _), seven y.lastEntry]; simp [e]

/-! ### Blocks -/
theorem cl_word (v : Vtx 7) : (v.val ~r Dg (cl v)) ∧ dg (cl v) 0 = 1 := by
  have h := tF _ (ix_lt v)
  unfold chkF at h
  rw [digs_eq] at h
  have h := (and_t.mp (and_t.mp (and_t.mp h).2).2).2
  rw [ev_eq] at h
  change _ = true at h
  have l := dg_lt (ix v)
  have fin : ∀ (n : Nat) (a b c d e f g : Nat), a = 1 → Dg (cl v) = [a,b,c,d,e,f,g] → v.val.rotate n = [a,b,c,d,e,f,g] →
      (v.val ~r Dg (cl v)) ∧ dg (cl v) 0 = 1 := by
    intro n a b c d e f g ha p q
    refine ⟨⟨n,q.trans p.symm⟩,?_⟩
    have : dg (cl v) 0 = a := by
      unfold Dg at p
      exact (List.cons.inj p).1
    rw [this, ha]
  rw [seven v] at fin
  have fin := fun n a b c d e f g h1 h2 h3 => fin n a b c d e f g h1 h2 h3
  rw [seven v]
  simp only [or_t, and_t] at h
  rcases h with ⟨o,h⟩|⟨o,h⟩|⟨o,h⟩|⟨o,h⟩|⟨o,h⟩|⟨o,h⟩|⟨o,h⟩
  · exact fin 0 _ _ _ _ _ _ _ (beq_t.mp o) (is_ok h (l _) (l _) (l _) (l _) (l _) (l _) (l _)) rfl
  · exact fin 1 _ _ _ _ _ _ _ (beq_t.mp o) (is_ok h (l _) (l _) (l _) (l _) (l _) (l _) (l _)) rfl
  · exact fin 2 _ _ _ _ _ _ _ (beq_t.mp o) (is_ok h (l _) (l _) (l _) (l _) (l _) (l _) (l _)) rfl
  · exact fin 3 _ _ _ _ _ _ _ (beq_t.mp o) (is_ok h (l _) (l _) (l _) (l _) (l _) (l _) (l _)) rfl
  · exact fin 4 _ _ _ _ _ _ _ (beq_t.mp o) (is_ok h (l _) (l _) (l _) (l _) (l _) (l _) (l _)) rfl
  · exact fin 5 _ _ _ _ _ _ _ (beq_t.mp o) (is_ok h (l _) (l _) (l _) (l _) (l _) (l _) (l _)) rfl
  · exact fin 6 _ _ _ _ _ _ _ (beq_t.mp o) (is_ok h (l _) (l _) (l _) (l _) (l _) (l _) (l _)) rfl

theorem cl_ne {v w : Vtx 7} (dis : apart v w) : cl v ≠ cl w := by
  intro e
  apply dis
  have a := (cl_word v).1
  rw [e] at a
  exact a.trans (cl_word w).1.symm

theorem same_head {l m : List ℕ} (nd : l.Nodup) (r : l ~r m) (x : ℕ) (hl : l.head? = some x) (hm : m.head? = some x) : l = m := by
  obtain ⟨n,rfl⟩ := r
  cases l with
  | nil => simp at hl
  | cons a t =>
    have ne : 0 < (a::t).length := by simp
    rw [← List.rotate_mod] at hm ⊢
    set k := n % (a::t).length with hk
    have lt : k < (a::t).length := Nat.mod_lt _ ne
    have h0 : ((a::t).rotate k).head? = (a::t)[k]? := by
      rw [List.head?_rotate lt]
    rw [h0] at hm
    have e0 : (a::t)[0]? = some x := by simpa using hl
    have : k = 0 := by
      have := (List.nodup_iff_getElem?_ne_getElem?.mp nd)
      by_contra no
      exact this 0 k (by omega) lt (e0.trans hm.symm)
    rw [this]
    simp

theorem cl_rot {v w : Vtx 7} (h : v.val ~r w.val) : cl v = cl w := by
  have a := cl_word v
  have b := cl_word w
  have lv : cl v < 5040 := lt_trans (cl_lt v) (by decide)
  have lw : cl w < 5040 := lt_trans (cl_lt w) (by decide)
  have e := same_head (word_ok lv).1 ((a.1.symm.trans h).trans b.1) 1 (by simp [Dg, a.2]) (by simp [Dg, b.2])
  have e := cw_Dg (cw_lt _) (cw_lt _) e
  rcases lt_trichotomy (cl v) (cl w) with q|q|q
  · have := cw_mono lw q; omega
  · exact q
  · have := cw_mono lv q; omega

theorem small_ix (i : Fin 720) : i.1 < 5040 := lt_trans i.2 (by decide)
/-- one vertex of every block -/
noncomputable def reps : List (Vtx 7) := (List.finRange 720).map fun i => ver ⟨i.1,small_ix i⟩

theorem ix_ver (x : Fin 5040) : ix (ver x) = x := ix_eq x.2 rfl

theorem reps_cl : reps.map cl = List.range 720 := by
  unfold reps
  rw [List.map_map]
  have : (cl ∘ fun i : Fin 720 => ver ⟨i.1,small_ix i⟩) = Fin.val := by
    funext i
    simp only [Function.comp_def, cl, ix_ver]
    exact beq_t.mp (all_ok tI i.1 i.2)
  rw [this, List.map_coe_finRange_eq_range]

theorem reps_len : reps.length = 720 := by
  have := congrArg List.length reps_cl
  simpa using this

theorem reps_apart : reps.Pairwise apart := by
  have n : (reps.map cl).Nodup := by rw [reps_cl]; exact List.nodup_range
  unfold List.Nodup at n
  rw [List.pairwise_map] at n
  exact n.imp (fun h k => h (cl_rot k))

theorem reps_cover (v : Vtx 7) : ∃ e ∈ reps, (v : List ℕ) ~r (e : List ℕ) := by
  have m : cl v ∈ reps.map cl := by rw [reps_cl]; exact List.mem_range.mpr (cl_lt v)
  obtain ⟨e,he,h⟩ := List.mem_map.mp m
  refine ⟨e,he,?_⟩
  by_contra no
  exact cl_ne (v := v) (w := e) no h.symm

theorem reps_sum (f : Nat → Int) : (reps.map fun v => f (cl v)).sum = ((List.range 720).map f).sum := by
  rw [← reps_cl, List.map_map]; rfl

end N7
