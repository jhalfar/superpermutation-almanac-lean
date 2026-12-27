import Auto.Core
import Cert.WSpec
import Cert.RSpec

/-!
# The constants are sound

`Snd t r d m M a`: if a rule holds along rows `rest` that continue a sequence with `t` links of weight 4, `r` rows, `d`
holes and the potentials `m`, `M`, then `a` answers `false` at the last word and the marks of that sequence. A state built
by `St` from a table that lists the successors (`TOK`) is sound if the following states are (`step`), and if the six states
behind the first row are sound and the search from the start word answers `true`, then `KStmt16` holds (`kstmt_of_auto`).
Everything is for any rule `code`, any potentials and any cut that is monotone in them.
-/

namespace SuperpermLowerBounds
namespace Auto

open S (PermW WLink DoorEq)
open PS (TRow PCont LinkK IsSeq relabSeq encB)
open KS (fK RuleK)
open K16 (NoJSAlong KStmt16 tau2)
open Cert

theorem and'_false_right (a : Bool) : and' a false = false := by cases a <;> rfl
theorem and'_true {a b : Bool} (h1 : a = true) (h2 : b = true) : and' a b = true := by rw [h1, h2]

/-! ### The bits -/

theorem bitOf_inj {a b : ℕ} (h : bitOf a = bitOf b) : a = b := by
  unfold bitOf at h
  by_cases ha : a < 720 <;> by_cases hb : b < 720
  · rw [show Nat.blt a 720 = true from by simp [Nat.blt_eq, ha],
      show Nat.blt b 720 = true from by simp [Nat.blt_eq, hb], Bool.cond_true, Bool.cond_true] at h
    omega
  · rw [show Nat.blt a 720 = true from by simp [Nat.blt_eq, ha],
      show Nat.blt b 720 = false from by rw [Bool.eq_false_iff]; simpa [Nat.blt_eq] using hb,
      Bool.cond_true, Bool.cond_false] at h
    omega
  · rw [show Nat.blt b 720 = true from by simp [Nat.blt_eq, hb],
      show Nat.blt a 720 = false from by rw [Bool.eq_false_iff]; simpa [Nat.blt_eq] using ha,
      Bool.cond_true, Bool.cond_false] at h
    omega
  · rw [show Nat.blt b 720 = false from by rw [Bool.eq_false_iff]; simpa [Nat.blt_eq] using hb,
      show Nat.blt a 720 = false from by rw [Bool.eq_false_iff]; simpa [Nat.blt_eq] using ha,
      Bool.cond_false, Bool.cond_false] at h
    exact h

/-- The bit of the class of a coded word. -/
noncomputable def crk2 (q : ℕ) : ℕ := bitOf (crkT q)

section Engine

variable {wrec nx : ℕ → ℕ} {ws : ℕ}

theorem crk2_inj (CE : CEnc (encB 7) crkT nx wrec ws) {u v : List ℕ} (hu : PermW 7 u) (hv : PermW 7 v)
    (h : crk2 (encB 7 u) = crk2 (encB 7 v)) : u ~r v :=
  CE.crk_inj u v hu hv (bitOf_inj h)

/-- Marks of words of new classes have no bit in common with the marks used. -/
theorem land_zero (CE : CEnc (encB 7) crkT nx wrec ws) {B M : ℕ} {used row : List (List ℕ)}
    (hB : MInvN (encB 7) crk2 B used) (hM : MInvN (encB 7) crk2 M row)
    (hu : ∀ u ∈ used, PermW 7 u) (hr : ∀ u ∈ row, PermW 7 u) (hn : ∀ u ∈ used, ∀ w ∈ row, ¬ u ~r w) :
    Nat.land B M = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  show Nat.testBit (B &&& M) i = Nat.testBit 0 i
  rw [Nat.testBit_and, Nat.zero_testBit]
  cases h1 : Nat.testBit B i
  · rfl
  · cases h2 : Nat.testBit M i
    · rfl
    · obtain ⟨u, hu1, e1⟩ := hB i h1
      obtain ⟨w, hw1, e2⟩ := hM i h2
      exact absurd (crk2_inj CE (hu u hu1) (hr w hw1) (e1.symm.trans e2)) (hn u hu1 w hw1)

theorem minv_lor {B M : ℕ} {used row : List (List ℕ)}
    (hB : MInvN (encB 7) crk2 B used) (hM : MInvN (encB 7) crk2 M row) :
    MInvN (encB 7) crk2 (Nat.lor B M) (used ++ row) := by
  intro j hj
  have hj' : Nat.testBit (B ||| M) j = true := hj
  rw [Nat.testBit_or, Bool.or_eq_true] at hj'
  rcases hj' with h | h
  · obtain ⟨u, hu, e⟩ := hB j h
    exact ⟨u, List.mem_append_left _ hu, e⟩
  · obtain ⟨u, hu, e⟩ := hM j h
    exact ⟨u, List.mem_append_right _ hu, e⟩

theorem rowS_succ (f : ℕ → N) (B n j mk x M : ℕ) :
    rowS f B (n + 1) j mk x M =
      (bif Nat.beq mk 0 then true
      else bif Nat.beq (mk % 2) 1 then
        ite' (Nat.beq (Nat.land B (Nat.lor M (2 ^ bitOf (x % 1024)))) 0)
          (bif Nat.beq (mk / 2) 0 then
              f j (x / 1024 % 8192) (Nat.lor B (Nat.lor M (2 ^ bitOf (x % 1024))))
            else and' (f j (x / 1024 % 8192) (Nat.lor B (Nat.lor M (2 ^ bitOf (x % 1024)))))
              (rowS f B n (j + 1) (mk / 2) (x / 8388608) (Nat.lor M (2 ^ bitOf (x % 1024)))))
          true
      else rowS f B n (j + 1) (mk / 2) (x / 8388608) (Nat.lor M (2 ^ bitOf (x % 1024)))) := rfl

/-- The walk along a row meets the row that the sequence takes. -/
theorem rowS_complete (CE : CEnc (encB 7) crkT nx wrec ws) (f : ℕ → N) {B : ℕ} {used : List (List ℕ)}
    (hB : MInvN (encB 7) crk2 B used) (hused : ∀ u ∈ used, PermW 7 u) :
    ∀ (R : List (List ℕ)) (n j mk : ℕ) (v : List ℕ) (x M : ℕ) (done : List (List ℕ)),
      R.length ≤ n → (mk / 2 ^ R.length) % 2 = 1 → (∀ w ∈ done ++ v :: R, PermW 7 w) →
      List.IsChain (DoorEq 7) (v :: R) → OrbOK crkT nx (n + 1) (encB 7 v) x →
      MInvN (encB 7) crk2 M done → (∀ u ∈ used, ∀ w ∈ done ++ v :: R, ¬ u ~r w) →
      (∀ B', MInvN (encB 7) crk2 B' (used ++ (done ++ v :: R)) →
        f (j + R.length) (encB 7 ((v :: R).getLast (List.cons_ne_nil v R))) B' = false) →
      rowS f B (n + 1) j mk x M = false := by
  intro R
  induction R with
  | nil =>
    intro n j mk v x M done _ hbit hperm _ hx hM hnew hfin
    have hb : mk % 2 = 1 := by simpa using hbit
    have hM' : MInvN (encB 7) crk2 (Nat.lor M (2 ^ bitOf (x % 1024))) (done ++ [v]) := by
      rw [hx.1]; exact minvN_or hM v
    rw [rowS_succ, beqF (by omega : mk ≠ 0), Bool.cond_false, beqT hb, Bool.cond_true, hx.2.1,
      beqT (land_zero CE hB hM' hused hperm hnew)]
    have hf := hfin _ (minv_lor hB hM')
    simp only [List.length_nil, Nat.add_zero, List.getLast_singleton] at hf
    show (bif Nat.beq (mk / 2) 0 then _ else and' _ _) = false
    rw [hf]
    cases Nat.beq (mk / 2) 0 <;> rfl
  | cons v' R' ih =>
    intro n j mk v x M done hn hbit hperm hdoor hx hM hnew hfin
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only [List.length_cons] at hn; omega⟩
    have hv : PermW 7 v := hperm v (by simp)
    have hdc := List.isChain_cons_cons.mp hdoor
    have e1 : done ++ v :: v' :: R' = (done ++ [v]) ++ v' :: R' := by simp
    have hM' : MInvN (encB 7) crk2 (Nat.lor M (2 ^ bitOf (x % 1024))) (done ++ [v]) := by
      rw [hx.1]; exact minvN_or hM v
    have hmk0 : mk ≠ 0 := by
      intro h; rw [h] at hbit; simp at hbit
    have hbit' : (mk / 2 / 2 ^ R'.length) % 2 = 1 := by
      have e : mk / 2 / 2 ^ R'.length = mk / 2 ^ (v' :: R').length := by
        rw [Nat.div_div_eq_div_mul, List.length_cons, Nat.pow_succ, Nat.mul_comm]
      rw [e]; exact hbit
    have hmk2 : mk / 2 ≠ 0 := by
      intro h; rw [h] at hbit'; simp at hbit'
    have hx3 := hx.2.2
    rw [CE.nx_eq v v' hv hdc.1] at hx3
    have hrec : rowS f B (m + 1) (j + 1) (mk / 2) (x / 8388608) (Nat.lor M (2 ^ bitOf (x % 1024))) = false := by
      apply ih m (j + 1) (mk / 2) v' (x / 8388608) _ (done ++ [v])
        (by simp only [List.length_cons] at hn; omega) hbit' (by rw [← e1]; exact hperm) hdc.2 hx3 hM'
        (by rw [← e1]; exact hnew)
      intro B' hB'
      rw [← e1] at hB'
      have h := hfin B' hB'
      rw [List.getLast_cons (List.cons_ne_nil v' R')] at h
      rw [show j + 1 + R'.length = j + (v' :: R').length from by simp only [List.length_cons]; omega]
      exact h
    rw [rowS_succ, beqF hmk0, Bool.cond_false, hrec, beqF hmk2, Bool.cond_false]
    have hz : Nat.land B (Nat.lor M (2 ^ bitOf (x % 1024))) = 0 :=
      land_zero CE hB hM' hused (fun u hu => hperm u (by rw [e1]; exact List.mem_append_left _ hu))
        (fun u hu w hw => hnew u hu w (by rw [e1]; exact List.mem_append_left _ hw))
    rw [beqT hz]
    cases Nat.beq (mk % 2) 1
    · rfl
    · exact and'_false_right _

theorem succS_succ (f : ℕ → N) (B : ℕ) (js : Bool) (cq mk n x : ℕ) :
    succS f B js cq mk (n + 1) x =
      (bif Nat.beq (jsC js cq (x % 1024) mk) 0 then succS f B js cq mk n (x / P138)
      else and' (rowS f B 6 0 (jsC js cq (x % 1024) mk) (x % P138) 0) (succS f B js cq mk n (x / P138))) := rfl

theorem rowS_zero_mask (f : ℕ → N) (B n j x M : ℕ) : rowS f B n j 0 x M = true := by cases n <;> rfl

theorem succS_complete (f : ℕ → N) (B : ℕ) (js : Bool) (cq mk : ℕ) :
    ∀ (n x i : ℕ), i < n →
      rowS f B 6 0 (jsC js cq (slotX x i % 1024) mk) (slotX x i) 0 = false → succS f B js cq mk n x = false := by
  intro n
  induction n with
  | zero => intro x i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    intro x i hi hw
    rw [succS_succ]
    cases i with
    | zero =>
      have e : slotX x 0 = x % P138 := by simp [slotX]
      rw [e, Nat.mod_mod_of_dvd _ (by norm_num : (1024 : ℕ) ∣ P138)] at hw
      have h0 : jsC js cq (x % 1024) mk ≠ 0 := by
        intro h; rw [h, rowS_zero_mask] at hw; cases hw
      rw [beqF h0, Bool.cond_false, hw]
    | succ i =>
      have e : slotX x (i + 1) = slotX (x / P138) i := by
        unfold slotX
        rw [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm]
      rw [e] at hw
      rw [ih (x / P138) i (by omega) hw]
      cases Nat.beq (jsC js cq (x % 1024) mk) 0
      · exact and'_false_right _
      · rfl

end Engine

/-! ### Sound states -/

section Rule

variable (code : ℕ → ℕ → ℕ → ℕ) (fN fS : ℕ → ℕ → ℕ → ℤ) (cut : ℕ → ℕ → ℕ → ℤ → ℤ → Bool)

/-- What is asked of the rows behind a sequence. -/
def Hyp (last : List ℕ) (used : List (List ℕ)) (B : ℕ) (rest : List TRow) : Prop :=
  PermW 7 last ∧ (∀ u ∈ used, PermW 7 u) ∧ MInvN (encB 7) crk2 B used ∧ PCont 7 last used rest ∧ NoJSAlong 7 last rest

/-- The state `a` is sound for the label `t r d m M`. -/
def Snd (t r d : ℕ) (m M : ℤ) (a : N) : Prop :=
  ∀ last used B rest, Hyp last used B rest → RuleK 7 code fN fS cut t r d m M rest → a (encB 7 last) B = false

/-- The same for the continuations that begin with a link of kind `kd`. -/
def Part (kd t r d : ℕ) (m M : ℤ) (a : N) : Prop :=
  ∀ last used B Q rest, Hyp last used B ((kd, Q) :: rest) →
    RuleK 7 code fN fS cut t r d m M ((kd, Q) :: rest) → a (encB 7 last) B = false

/-- The cut allows more for a larger `m` and a larger `M`. -/
def CutMono : Prop := ∀ t r d (m m' M M' : ℤ), m ≤ m' → M ≤ M' → cut t r d m M = true → cut t r d m' M' = true

variable {code fN fS cut}

theorem ruleK_le (hc : CutMono cut) : ∀ (rest : List TRow) (t r d : ℕ) (m m' M M' : ℤ), m ≤ m' → M ≤ M' →
    RuleK 7 code fN fS cut t r d m M rest → RuleK 7 code fN fS cut t r d m' M' rest
  | [], _, _, _, _, _, _, _, _, _, h => h
  | (kd, Q) :: rest, t, r, d, m, m', M, M', h1, h2, h => by
    simp only [RuleK] at h ⊢
    exact ⟨h.1, h.2.1, hc _ _ _ _ _ _ _ (min_le_min_right _ h1) (max_le_max_right _ h2) h.2.2.1,
      ruleK_le hc rest _ _ _ _ _ _ _ (min_le_min_right _ h1) (max_le_max_right _ h2) h.2.2.2⟩

theorem Snd.le (hc : CutMono cut) {t r d : ℕ} {m m' M M' : ℤ} {a : N} (h : Snd code fN fS cut t r d m' M' a)
    (h1 : m ≤ m') (h2 : M ≤ M') : Snd code fN fS cut t r d m M a :=
  fun last used B rest hh hr => h last used B rest hh (ruleK_le hc rest _ _ _ _ _ _ _ h1 h2 hr)

/-- No continuation of kind `kd` begins at the label. -/
def noK (code : ℕ → ℕ → ℕ → ℕ) (f : ℕ → ℕ → ℕ → ℤ) (cut : ℕ → ℕ → ℕ → ℤ → ℤ → Bool) (kd t r d : ℕ) (m M : ℤ) : Bool :=
  !(Nat.beq (code t r d) 4 || Nat.beq (code t r d) (2 + kd)) || !cut t r d (min m (f t r d)) (max M (f t r d))

theorem part_noK {kd t r d : ℕ} {m M : ℤ} {a : N} (h : noK code (fK fN fS kd) cut kd t r d m M = true) :
    Part code fN fS cut kd t r d m M a := by
  intro last used B Q rest _ hr
  simp only [RuleK] at hr
  unfold noK at h
  rw [hr.2.2.1] at h
  rcases hr.2.1 with h1 | h1 <;> simp [h1] at h

/-- Both kinds: a state that asks the light and the heavy successors. -/
theorem snd_both {t r d : ℕ} {m M : ℤ} {a b : N} (h1 : Nat.beq (code t r d) 1 = false)
    (ha : Part code fN fS cut 0 t r d m M a) (hb : Part code fN fS cut 1 t r d m M b) :
    Snd code fN fS cut t r d m M (fun q B => and' (a q B) (b q B)) := by
  intro last used B rest hh hr
  cases rest with
  | nil =>
    simp only [RuleK] at hr
    rw [beqT hr] at h1; cases h1
  | cons x rest =>
    obtain ⟨kd, Q⟩ := x
    have hkd : kd ≤ 1 := by simp only [RuleK] at hr; exact hr.1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hkd with rfl | rfl
    · show and' (a _ _) (b _ _) = false
      rw [ha last used B Q rest hh hr]
    · show and' (a _ _) (b _ _) = false
      rw [hb last used B Q rest hh hr]
      exact and'_false_right _

/-- One kind only. -/
theorem snd_light {t r d : ℕ} {m M : ℤ} {a : N} (h1 : Nat.beq (code t r d) 1 = false)
    (hv : noK code fS cut 1 t r d m M = true) (ha : Part code fN fS cut 0 t r d m M a) :
    Snd code fN fS cut t r d m M a := by
  intro last used B rest hh hr
  have h := snd_both (b := dead) h1 ha (part_noK (by simpa [fK] using hv)) last used B rest hh hr
  cases ha' : a (encB 7 last) B
  · rfl
  · simp [ha', dead, and'] at h

/-! ### One step -/

/-- The table `T` lists the entries `leaf mk q` (`leafL`: the light successors, `leafH`: the heavy ones). -/
def TOK (leaf : ℕ → ℕ → L6) (T : ℕ → W L6) (mk : ℕ) : Prop := ∀ q, q < 5040 → T q = W.mk (leaf mk q)

/-- Nothing can follow at once: the rule does not hold here and no link passes the cut. -/
def nowDead (code : ℕ → ℕ → ℕ → ℕ) (fN fS : ℕ → ℕ → ℕ → ℤ) (cut : ℕ → ℕ → ℕ → ℤ → ℤ → Bool)
    (t r d : ℕ) (m M : ℤ) : Bool :=
  !Nat.beq (code t r d) 1 && noK code fN cut 0 t r d m M && noK code fS cut 1 t r d m M

theorem snd_nowDead {t r d : ℕ} {m M : ℤ} (h : nowDead code fN fS cut t r d m M = true) (a : N) :
    Snd code fN fS cut t r d m M a := by
  unfold nowDead at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact snd_light h.1.1 h.2 (part_noK (by simpa [fK] using h.1.2))

/-- What is asked of the state `c` that follows a row of `j + 1` blocks: if the mask has its bit, `c` is sound; if not,
no row of this length can follow, either at once or because `dead` is sound there. -/
def Kid (code : ℕ → ℕ → ℕ → ℕ) (fN fS : ℕ → ℕ → ℕ → ℤ) (cut : ℕ → ℕ → ℕ → ℤ → ℤ → Bool)
    (mk j t r d : ℕ) (m M : ℤ) (c : N) : Prop :=
  bif Nat.beq (mk / 2 ^ j % 2) 1 then Snd code fN fS cut t r d m M c
  else bif Nat.beq (code t r d) 0 || nowDead code fN fS cut t r d m M then True
    else Snd code fN fS cut t r d m M dead

theorem kid_bit {mk j t r d : ℕ} {m M : ℤ} {c : N} (h : Kid code fN fS cut mk j t r d m M c)
    {last : List ℕ} {used : List (List ℕ)} {rest : List TRow}
    (hu : ∀ u ∈ used, PermW 7 u) (hl : PermW 7 last) (hp : PCont 7 last used rest) (hjs : NoJSAlong 7 last rest)
    (hr : RuleK 7 code fN fS cut t r d m M rest) : (mk / 2 ^ j) % 2 = 1 ∧ Snd code fN fS cut t r d m M c := by
  unfold Kid at h
  cases hb : Nat.beq (mk / 2 ^ j % 2) 1
  · exfalso
    rw [hb, Bool.cond_false] at h
    have hh : Hyp last used 0 rest := ⟨hl, hu, minvN_mono (minvN_zero _ _) (by simp), hp, hjs⟩
    rw [beqF (KS.ruleK_code_ne hr), Bool.false_or] at h
    have h' : Snd code fN fS cut t r d m M dead := by
      cases hd : nowDead code fN fS cut t r d m M
      · rw [hd, Bool.cond_false] at h; exact h
      · exact snd_nowDead hd dead
    have := h' last used 0 rest hh hr
    cases this
  · rw [hb, Bool.cond_true] at h
    exact ⟨Nat.eq_of_beq_eq_true hb, h⟩

theorem part_kids (F : WFacts) {kd t r d mk n : ℕ} {m M : ℤ} {sl : ℕ → ℕ} {f : ℕ → N}
    (hsl : ∀ u, PermW 7 u → SlotsOK crkT nxT n (sl (encB 7 u)))
    (hs : ∀ u v, PermW 7 u → PermW 7 v → LinkK 7 kd u v → ∃ i < n, slotD (sl (encB 7 u)) i = encB 7 v)
    (hk : ∀ j, j < 6 → Kid code fN fS cut mk j (t + kd) (r + 1) (d + (5 - j)) (min m (fK fN fS kd t r d))
      (max M (fK fN fS kd t r d)) (f j)) :
    Part code fN fS cut kd t r d m M (fun q B => succS f B true (wrecT q % 1024) mk n (sl q)) := by
  have CE := cenc F
  intro last used B Q rest hh hr
  obtain ⟨hlast, hused, hB, hcont, hjs⟩ := hh
  cases Q with
  | nil => exact hcont.elim
  | cons v R =>
    obtain ⟨hR, hperm, hlink, hdoor, hnew, hpw, hcont'⟩ := hcont
    simp only [RuleK] at hr
    obtain ⟨-, -, -, hr'⟩ := hr
    have hv : PermW 7 v := hperm v List.mem_cons_self
    rw [show 7 - 1 - (v :: R).length = 5 - R.length from by simp only [List.length_cons]; omega] at hr'
    have hused' : ∀ u ∈ used ++ v :: R, PermW 7 u := by
      intro u hu
      rcases List.mem_append.mp hu with h | h
      · exact hused u h
      · exact hperm u h
    have hl' := hperm _ (List.getLast_mem (List.cons_ne_nil v R))
    obtain ⟨hbit0, hsnd⟩ := kid_bit (hk R.length (by omega)) hused' hl' hcont' hjs.2 hr'
    obtain ⟨i, hi, hD⟩ := hs last v hlast hv hlink
    have hO := slotsOK_get (hsl last hlast) hi
    rw [hD] at hO
    have hbit : (jsC true (wrecT (encB 7 last) % 1024) (slotX (sl (encB 7 last)) i % 1024) mk / 2 ^ R.length) % 2 = 1 := by
      rw [CE.cq last hlast, hO.1]
      exact jsC_bit CE hlast hv hbit0 (fun _ => hjs.1)
    refine succS_complete f B true _ mk n _ i hi ?_
    refine rowS_complete CE f hB hused R 5 0 _ v _ 0 [] (by omega) hbit (by simpa using hperm) hdoor hO
      (minvN_zero _ _) (by simpa using hnew) ?_
    intro B' hB'
    rw [Nat.zero_add]
    exact hsnd _ (used ++ v :: R) B' rest ⟨hl', hused', by simpa using hB', hcont', hjs.2⟩ hr'

theorem snd_congr_part {kd t r d : ℕ} {m M : ℤ} {a b : N} (h : Part code fN fS cut kd t r d m M a)
    (F : WFacts) (e : ∀ q, q < 5040 → b q = a q) : Part code fN fS cut kd t r d m M b := by
  intro last used B Q rest hh hr
  rw [e _ (encB_lt F hh.1)]
  exact h last used B Q rest hh hr

theorem kids6 {P : ℕ → N → Prop} {c0 c1 c2 c3 c4 c5 : N} (h0 : P 0 c0) (h1 : P 1 c1) (h2 : P 2 c2) (h3 : P 3 c3)
    (h4 : P 4 c4) (h5 : P 5 c5) : ∀ j, j < 6 → P j (pick c0 c1 c2 c3 c4 c5 j) := by
  intro j hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

/-- The light successors, from a table. -/
theorem part_light (F : WFacts) {t r d mk : ℕ} {m M : ℤ} {T : ℕ → W L6} (hT : TOK leafL T mk) {c0 c1 c2 c3 c4 c5 : N}
    (hk : ∀ j, j < 6 → Kid code fN fS cut mk j t (r + 1) (d + (5 - j)) (min m (fN t r d))
      (max M (fN t r d)) (pick c0 c1 c2 c3 c4 c5 j)) :
    Part code fN fS cut 0 t r d m M (St T c0 c1 c2 c3 c4 c5) := by
  have CE := cenc F
  refine snd_congr_part (part_kids F (n := 6) (sl := fun q => wrecT q / 1024) (f := pick c0 c1 c2 c3 c4 c5)
    CE.slots3 (fun u v hu hv h => CE.s3 u v hu hv (h.1 rfl)) (by simpa [fK] using hk)) F ?_
  intro q hq
  funext B
  show @W.rec L6 (fun _ => Bool) (fun g => g c0 c1 c2 c3 c4 c5 B) (T q) = _
  rw [hT q hq]
  rfl

/-- The heavy successors, from a table. -/
theorem part_heavy (F : WFacts) {t r d mk : ℕ} {m M : ℤ} {T : ℕ → W L6} (hT : TOK leafH T mk) {c0 c1 c2 c3 c4 c5 : N}
    (hk : ∀ j, j < 6 → Kid code fN fS cut mk j (t + 1) (r + 1) (d + (5 - j)) (min m (fS t r d))
      (max M (fS t r d)) (pick c0 c1 c2 c3 c4 c5 j)) :
    Part code fN fS cut 1 t r d m M (St T c0 c1 c2 c3 c4 c5) := by
  have CE := cenc F
  refine snd_congr_part (part_kids F (n := 24) (sl := fun q => wrecT q / 1024 / 2 ^ 828)
    (f := pick c0 c1 c2 c3 c4 c5) CE.slots4 (fun u v hu hv h => CE.s4 u v hu hv (h.2 rfl))
    (by simpa [fK] using hk)) F ?_
  intro q hq
  funext B
  show @W.rec L6 (fun _ => Bool) (fun g => g c0 c1 c2 c3 c4 c5 B) (T q) = _
  rw [hT q hq]
  rfl

/-! ### One label at a time

The generated lemmas use these. All following labels have the same potentials, rounded up to `m'`, `M'`. -/

theorem Kid.le (hc : CutMono cut) {mk j t r d : ℕ} {m m' M M' : ℤ} {c : N} (h : Kid code fN fS cut mk j t r d m' M' c)
    (h1 : m ≤ m') (h2 : M ≤ M') : Kid code fN fS cut mk j t r d m M c := by
  unfold Kid at h ⊢
  cases hb : Nat.beq (mk / 2 ^ j % 2) 1
  · rw [hb, Bool.cond_false] at h
    rw [Bool.cond_false]
    cases h0 : (Nat.beq (code t r d) 0 || nowDead code fN fS cut t r d m M)
    · rw [Bool.cond_false]
      rw [Bool.or_eq_false_iff] at h0
      rw [h0.1, Bool.false_or] at h
      cases hd : nowDead code fN fS cut t r d m' M'
      · rw [hd, Bool.cond_false] at h
        exact h.le hc h1 h2
      · exact (snd_nowDead hd dead).le hc h1 h2
    · trivial
  · rw [hb, Bool.cond_true] at h
    rw [Bool.cond_true]
    exact h.le hc h1 h2

/-- What is evaluated for a label with light successors only. -/
def okL (code : ℕ → ℕ → ℕ → ℕ) (fN fS : ℕ → ℕ → ℕ → ℤ) (cut : ℕ → ℕ → ℕ → ℤ → ℤ → Bool)
    (t r d : ℕ) (m M m' M' : ℤ) : Bool :=
  !Nat.beq (code t r d) 1 && noK code fS cut 1 t r d m M && decide (min m (fN t r d) ≤ m') &&
    decide (max M (fN t r d) ≤ M')

theorem stepL (F : WFacts) (hc : CutMono cut) {t r d mk : ℕ} {m M m' M' : ℤ} {T : ℕ → W L6} (hT : TOK leafL T mk)
    {c0 c1 c2 c3 c4 c5 : N} (h : okL code fN fS cut t r d m M m' M' = true)
    (h0 : Kid code fN fS cut mk 0 t (r + 1) (d + 5) m' M' c0) (h1 : Kid code fN fS cut mk 1 t (r + 1) (d + 4) m' M' c1)
    (h2 : Kid code fN fS cut mk 2 t (r + 1) (d + 3) m' M' c2) (h3 : Kid code fN fS cut mk 3 t (r + 1) (d + 2) m' M' c3)
    (h4 : Kid code fN fS cut mk 4 t (r + 1) (d + 1) m' M' c4) (h5 : Kid code fN fS cut mk 5 t (r + 1) d m' M' c5) :
    Snd code fN fS cut t r d m M (St T c0 c1 c2 c3 c4 c5) := by
  unfold okL at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  refine snd_light h.1.1.1 h.1.1.2 (part_light F hT ?_)
  intro j hj
  have := kids6 (P := fun j c => Kid code fN fS cut mk j t (r + 1) (d + (5 - j)) m' M' c) h0 h1 h2 h3 h4 h5 j hj
  exact this.le hc h.1.2 h.2

/-- A label at which the rule itself holds. -/
def found : N := fun _ _ => false

theorem snd_found (t r d : ℕ) (m M : ℤ) : Snd code fN fS cut t r d m M found := fun _ _ _ _ _ _ => rfl

/-! ### Cutting -/

theorem rowS_of_calls (f : ℕ → N) (B : ℕ) : ∀ (n j mk x M : ℕ), (∀ k ∈ rowK B n j mk x M, f k.1 k.2.1 k.2.2 = true) →
    rowS f B n j mk x M = true := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro j mk x M h
    have e : rowK B (n + 1) j mk x M =
      (bif Nat.beq mk 0 then []
      else bif Nat.beq (mk % 2) 1 then
        bif Nat.beq (Nat.land B (Nat.lor M (2 ^ bitOf (x % 1024)))) 0 then
          (j, x / 1024 % 8192, Nat.lor B (Nat.lor M (2 ^ bitOf (x % 1024)))) ::
            rowK B n (j + 1) (mk / 2) (x / 8388608) (Nat.lor M (2 ^ bitOf (x % 1024)))
        else []
      else rowK B n (j + 1) (mk / 2) (x / 8388608) (Nat.lor M (2 ^ bitOf (x % 1024)))) := rfl
    rw [e] at h
    rw [rowS_succ]
    cases h0 : Nat.beq mk 0
    · rw [h0, Bool.cond_false] at h
      rw [Bool.cond_false]
      cases h1 : Nat.beq (mk % 2) 1
      · rw [h1, Bool.cond_false] at h
        rw [Bool.cond_false]
        exact ih _ _ _ _ h
      · rw [h1, Bool.cond_true] at h
        rw [Bool.cond_true]
        cases h2 : Nat.beq (Nat.land B (Nat.lor M (2 ^ bitOf (x % 1024)))) 0
        · rfl
        · rw [h2, Bool.cond_true] at h
          have a1 := h _ List.mem_cons_self
          have a2 := ih _ _ _ _ (fun k hk => h k (List.mem_cons_of_mem _ hk))
          show (bif Nat.beq (mk / 2) 0 then _ else and' _ _) = true
          cases Nat.beq (mk / 2) 0
          · exact and'_true a1 a2
          · exact a1
    · rfl

theorem succS_of_calls (f : ℕ → N) (B : ℕ) (js : Bool) (cq mk : ℕ) : ∀ (n x : ℕ),
    (∀ k ∈ succK B js cq mk n x, f k.1 k.2.1 k.2.2 = true) → succS f B js cq mk n x = true := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro x h
    have h' : ∀ k ∈ rowK B 6 0 (jsC js cq (x % 1024) mk) (x % P138) 0 ++ succK B js cq mk n (x / P138),
      f k.1 k.2.1 k.2.2 = true := h
    have h1 := rowS_of_calls f B 6 0 (jsC js cq (x % 1024) mk) (x % P138) 0 (fun k hk => h' k (List.mem_append_left _ hk))
    have h2 := ih (x / P138) (fun k hk => h' k (List.mem_append_right _ hk))
    rw [succS_succ]
    cases Nat.beq (jsC js cq (x % 1024) mk) 0
    · exact and'_true h1 h2
    · exact h2

theorem allK_spec {f : ℕ → N} : ∀ {L : List (ℕ × ℕ × ℕ)}, AllK f L → ∀ k ∈ L, f k.1 k.2.1 k.2.2 = true
  | [], _, _, h => by cases h
  | x :: L, h, k, hk => by
    rcases List.mem_cons.mp hk with rfl | hk
    · exact h.1
    · exact allK_spec h.2 k hk

/-- A state answers `true` if every call that it makes does. -/
theorem node_light {T : ℕ → W L6} {mk : ℕ} (hT : TOK leafL T mk) {c0 c1 c2 c3 c4 c5 : N} (q B : ℕ)
    (L : List (ℕ × ℕ × ℕ)) (hq : Nat.blt q 5040 = true)
    (hL : succK B true (wrecT q % 1024) mk 6 (wrecT q / 1024) = L) (h : AllK (pick c0 c1 c2 c3 c4 c5) L) :
    St T c0 c1 c2 c3 c4 c5 q B = true := by
  show @W.rec L6 (fun _ => Bool) (fun g => g c0 c1 c2 c3 c4 c5 B) (T q) = true
  rw [hT q (by simpa [Nat.blt_eq] using hq)]
  exact succS_of_calls _ B true _ mk 6 _ (by rw [hL]; exact allK_spec h)

/-! One call in front of a list, one lemma per state (so the kernel never compares two calls by evaluation). -/
theorem kc0 (c0 c1 c2 c3 c4 c5 : N) (q B : ℕ) (L : List (ℕ × ℕ × ℕ)) (h : c0 q B = true)
    (hL : AllK (pick c0 c1 c2 c3 c4 c5) L) : AllK (pick c0 c1 c2 c3 c4 c5) ((0, q, B) :: L) := ⟨h, hL⟩
theorem kc1 (c0 c1 c2 c3 c4 c5 : N) (q B : ℕ) (L : List (ℕ × ℕ × ℕ)) (h : c1 q B = true)
    (hL : AllK (pick c0 c1 c2 c3 c4 c5) L) : AllK (pick c0 c1 c2 c3 c4 c5) ((1, q, B) :: L) := ⟨h, hL⟩
theorem kc2 (c0 c1 c2 c3 c4 c5 : N) (q B : ℕ) (L : List (ℕ × ℕ × ℕ)) (h : c2 q B = true)
    (hL : AllK (pick c0 c1 c2 c3 c4 c5) L) : AllK (pick c0 c1 c2 c3 c4 c5) ((2, q, B) :: L) := ⟨h, hL⟩
theorem kc3 (c0 c1 c2 c3 c4 c5 : N) (q B : ℕ) (L : List (ℕ × ℕ × ℕ)) (h : c3 q B = true)
    (hL : AllK (pick c0 c1 c2 c3 c4 c5) L) : AllK (pick c0 c1 c2 c3 c4 c5) ((3, q, B) :: L) := ⟨h, hL⟩
theorem kc4 (c0 c1 c2 c3 c4 c5 : N) (q B : ℕ) (L : List (ℕ × ℕ × ℕ)) (h : c4 q B = true)
    (hL : AllK (pick c0 c1 c2 c3 c4 c5) L) : AllK (pick c0 c1 c2 c3 c4 c5) ((4, q, B) :: L) := ⟨h, hL⟩
theorem kc5 (c0 c1 c2 c3 c4 c5 : N) (q B : ℕ) (L : List (ℕ × ℕ × ℕ)) (h : c5 q B = true)
    (hL : AllK (pick c0 c1 c2 c3 c4 c5) L) : AllK (pick c0 c1 c2 c3 c4 c5) ((5, q, B) :: L) := ⟨h, hL⟩

/-- The same for a named state `f`, with every argument explicit (for generated lemmas). -/
theorem nodeS (f : N) (T : ℕ → W L6) (mk : ℕ) (hT : TOK leafL T mk) (c0 c1 c2 c3 c4 c5 : N) (hf : f = fun q B => @W.rec L6 (fun x => Bool) (fun g => g c0 c1 c2 c3 c4 c5 B) (T q)) (q B : ℕ)
    (L : List (ℕ × ℕ × ℕ)) (hq : Nat.blt q 5040 = true)
    (hL : succK B true (wrecT q % 1024) mk 6 (wrecT q / 1024) = L) (h : AllK (pick c0 c1 c2 c3 c4 c5) L) :
    f q B = true := hf ▸ node_light hT q B L hq hL h

theorem rootS (c0 c1 c2 c3 c4 c5 : N) (L : List (ℕ × ℕ × ℕ)) (hL : rowK 0 6 0 63 wsT 0 = L)
    (h : AllK (pick c0 c1 c2 c3 c4 c5) L) : rowS (pick c0 c1 c2 c3 c4 c5) 0 6 0 63 wsT 0 = true :=
  rowS_of_calls _ 0 6 0 63 wsT 0 (by rw [hL]; exact allK_spec h)

theorem tok_of_chunks (leaf : ℕ → ℕ → L6) (T : ℕ → W L6) (mk : ℕ) (h : AllN (fun k => AllN (fun q => T q = W.mk (leaf mk q)) (252 * k) 252) 0 20) :
    TOK leaf T mk := by
  intro q hq
  exact allN_spec (allN_spec h (q / 252) (Nat.zero_le _) (by omega)) q (by omega) (by omega)

/-- The entries of 252 words. One name per block, so that a kernel compares the blocks by their arguments. -/
def Chunk (leaf : ℕ → ℕ → L6) (T : ℕ → W L6) (mk lo : ℕ) : Prop := AllN (fun q => T q = W.mk (leaf mk q)) lo 252

theorem tok20 (leaf : ℕ → ℕ → L6) (T : ℕ → W L6) (mk : ℕ)
    (h0 : Chunk leaf T mk (nat_lit 0))
    (h1 : Chunk leaf T mk (nat_lit 252))
    (h2 : Chunk leaf T mk (nat_lit 504))
    (h3 : Chunk leaf T mk (nat_lit 756))
    (h4 : Chunk leaf T mk (nat_lit 1008))
    (h5 : Chunk leaf T mk (nat_lit 1260))
    (h6 : Chunk leaf T mk (nat_lit 1512))
    (h7 : Chunk leaf T mk (nat_lit 1764))
    (h8 : Chunk leaf T mk (nat_lit 2016))
    (h9 : Chunk leaf T mk (nat_lit 2268))
    (h10 : Chunk leaf T mk (nat_lit 2520))
    (h11 : Chunk leaf T mk (nat_lit 2772))
    (h12 : Chunk leaf T mk (nat_lit 3024))
    (h13 : Chunk leaf T mk (nat_lit 3276))
    (h14 : Chunk leaf T mk (nat_lit 3528))
    (h15 : Chunk leaf T mk (nat_lit 3780))
    (h16 : Chunk leaf T mk (nat_lit 4032))
    (h17 : Chunk leaf T mk (nat_lit 4284))
    (h18 : Chunk leaf T mk (nat_lit 4536))
    (h19 : Chunk leaf T mk (nat_lit 4788)) : TOK leaf T mk :=
  tok_of_chunks leaf T mk ⟨h19, ⟨h18, ⟨h17, ⟨h16, ⟨h15, ⟨h14, ⟨h13, ⟨h12, ⟨h11, ⟨h10, ⟨h9, ⟨h8, ⟨h7, ⟨h6, ⟨h5, ⟨h4, ⟨h3, ⟨h2, ⟨h1, ⟨h0, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-! ### The whole search -/

/-- **If the six states behind the first row are sound and the search from the start word answers `true`, the rule holds
along no sequence without a shiftable junction.** -/
theorem kstmt_of_auto (F : WFacts) {f : ℕ → N}
    (hf : ∀ j, j < 6 → Snd code fN fS cut 0 1 (5 - j) 0 0 (f j)) (hs : rowS f 0 6 0 63 wsT 0 = true) :
    KStmt16 7 true code fN fS cut := by
  have CE := cenc F
  intro x0 rest0 hL hjs hrule
  obtain ⟨kd0, Q0⟩ := x0
  have hQ0 : Q0 ≠ [] := hL.pieces_ne (kd0, Q0) List.mem_cons_self
  obtain ⟨v0, R0, rfl⟩ := List.exists_cons_of_ne_nil hQ0
  have hv0 : PermW 7 v0 := hL.words _ List.mem_cons_self v0 List.mem_cons_self
  have hL' := hL.relabel hv0
  have hrule' := KS.ruleK_relab v0 rest0 _ _ _ _ _ hrule
  have hjsA : NoJSAlong 7 ((v0 :: R0).getLast (List.cons_ne_nil _ _)) rest0 :=
    K16.noJSAlong_of_noJS rest0 (kd0, v0 :: R0) (List.cons_ne_nil _ _)
      (fun y hy => hL.pieces_ne y (List.mem_cons_of_mem _ hy)) (hjs rfl)
  have hg : v0.map (S.relab v0) = List.range' 1 7 := by
    rw [S.map_relab_self hv0.1, hv0.2.1]
  have hjsR : NoJSAlong 7
      ((List.range' 1 7 :: R0.map (List.map (S.relab v0))).getLast (List.cons_ne_nil _ _))
      (relabSeq v0 rest0) := by
    rw [← hg, K16.getLast_map_cons]
    exact K16.noJSAlong_relab (by omega) hv0 rest0 _
      (hL.words _ List.mem_cons_self _ (List.getLast_mem _))
      (fun y hy => hL.words y (List.mem_cons_of_mem _ hy)) hjsA
  have hshape : relabSeq v0 ((kd0, v0 :: R0) :: rest0) =
      (kd0, List.range' 1 7 :: R0.map (List.map (S.relab v0))) :: relabSeq v0 rest0 := by
    simp [relabSeq, S.map_relab_self hv0.1, hv0.2.1]
  rw [hshape] at hL'
  have elen : 7 - 1 - (kd0, v0 :: R0).2.length = 5 - (R0.map (List.map (S.relab v0))).length := by
    simp only [List.length_cons, List.length_map]
    omega
  rw [elen] at hrule'
  generalize R0.map (List.map (S.relab v0)) = R1 at hL' hrule' hjsR
  generalize relabSeq v0 rest0 = rest1 at hL' hrule' hjsR
  have hperm : ∀ w ∈ List.range' 1 7 :: R1, PermW 7 w :=
    hL'.words (kd0, List.range' 1 7 :: R1) List.mem_cons_self
  have hcl : List.Pairwise (fun a b => ¬ a ~r b)
      ((List.range' 1 7 :: R1) ++ (rest1.map Prod.snd).flatten) := by
    have := hL'.classes
    simp only [List.map_cons, List.flatten_cons] at this
    exact this
  have hcl' := List.pairwise_append.mp hcl
  have hsz := hL'.size_le (kd0, List.range' 1 7 :: R1) List.mem_cons_self
  have hR1 : R1.length ≤ 5 := by
    simp only [List.length_cons] at hsz
    omega
  have hdoor := S.door_chain (by norm_num) _ hperm
    (hL'.doors (kd0, List.range' 1 7 :: R1) List.mem_cons_self) hcl'.1
  have hcont := PS.pcont_of_seq (by norm_num) rest1 (kd0, List.range' 1 7 :: R1) (List.range' 1 7 :: R1)
    (List.cons_ne_nil _ _) hL' hcl'.2.2
  have hbit : (63 / 2 ^ R1.length) % 2 = 1 := by
    interval_cases h : R1.length <;> norm_num
  have h := rowS_complete CE f (B := 0) (used := []) (minvN_zero _ _) (by simp) R1 5 0 63 (List.range' 1 7) wsT 0 []
    hR1 hbit (by simpa using hperm) hdoor CE.ws (minvN_zero _ _) (by simp) (by
      intro B' hB'
      rw [Nat.zero_add]
      exact hf R1.length (by omega) _ (List.range' 1 7 :: R1) B' rest1
        ⟨hperm _ (List.getLast_mem _), hperm, by simpa using hB', hcont, hjsR⟩ hrule')
  rw [h] at hs
  cases hs

end Rule

end Auto
end SuperpermLowerBounds
