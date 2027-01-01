import Lanes
import Raw

/-! What a successful search in `Raw` says. -/
namespace N7
set_option exponentiation.threshold 40000
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

theorem ev_eq {α : Type} (n : Nat) (f : Nat → α) : ev n f = f n := by cases n <;> rfl

/-- index tables: blocks and last words of the rows from a word, and the five next words -/
structure Net where
  bl : Nat → Nat → Nat
  ls : Nat → Nat → Nat
  sc : Nat → Nat → Nat

/-- blocks `0..e` as a set of bits -/
def mk (bl : Nat → Nat) : Nat → Nat
  | 0 => 2^(bl 0)
  | e+1 => mk bl e ||| 2^(bl (e+1))

/-- the record of a word -/
def recOf (bl ls sc : Nat → Nat) : Nat :=
  pk 769 6 (fun e => mk bl e * 2^48 + ls e) + 2^4614 * (pk 10 6 bl + 2^60 * pk 13 5 sc)

structure Tab (tr : T) (N : Net) : Prop where
  rec_eq : ∀ x < 5040, get tr x = recOf (N.bl x) (N.ls x) (N.sc x)
  bl_lt : ∀ x < 5040, ∀ i < 6, N.bl x i < 720
  ls_lt : ∀ x < 5040, ∀ i < 6, N.ls x i < 5040
  sc_lt : ∀ x < 5040, ∀ j < 5, N.sc x j < 5040

theorem mk_lt {bl : Nat → Nat} {e : Nat} (h : ∀ i ≤ e, bl i < 720) : mk bl e < 2^720 := by
  induction e with
  | zero => exact Nat.pow_lt_pow_right (by decide) (h 0 (le_refl _))
  | succ e ih => exact Nat.or_lt_two_pow (ih (fun i hi => h i (by omega))) (Nat.pow_lt_pow_right (by decide) (h _ (le_refl _)))

theorem mk_pos (bl : Nat → Nat) (e : Nat) : 1 ≤ mk bl e := by
  induction e with
  | zero => exact Nat.one_le_two_pow
  | succ e ih => exact le_trans ih Nat.left_le_or

theorem mk_bit (bl : Nat → Nat) (e j : Nat) : (mk bl e).testBit j = true ↔ ∃ i ≤ e, bl i = j := by
  induction e with
  | zero => simp [mk, Nat.testBit_two_pow]
  | succ e ih =>
    rw [mk, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow]
    simp only [decide_eq_true_eq]
    constructor
    · rintro (⟨i,h,e'⟩|h)
      · exact ⟨i,by omega,e'⟩
      · exact ⟨_,le_refl _,h⟩
    · rintro ⟨i,h,e'⟩
      by_cases q : i = e+1
      · subst q; exact Or.inr e'
      · exact Or.inl ⟨i,by omega,e'⟩

/-- sum of prices of the blocks `0..e` -/
def ps (PR : Nat) (bl : Nat → Nat) : Nat → Nat
  | 0 => pr PR (bl 0)
  | e+1 => ps PR bl e + pr PR (bl (e+1))

theorem pr_le (PR c : Nat) : pr PR c ≤ 511 := by
  change Nat.land _ 511 ≤ 511
  exact Nat.and_le_right

theorem ps_le (PR : Nat) (bl : Nat → Nat) (e : Nat) : ps PR bl e ≤ 511 * (e+1) := by
  induction e with
  | zero => simpa [ps] using pr_le PR (bl 0)
  | succ e ih => have := pr_le PR (bl (e+1)); rw [ps]; omega

section rows
variable {tr : T} {N : Net} (ok : Tab tr N) {x : Nat} (hx : x < 5040)
include ok hx

theorem lane_lt : ∀ e < 6, mk (N.bl x) e * 2^48 + N.ls x e < 2^768 := by
  intro e he
  have a := mk_lt (bl := N.bl x) (e := e) (fun i hi => ok.bl_lt x hx i (by omega))
  have b := ok.ls_lt x hx e he
  have : (2:Nat)^768 = 2^720 * 2^48 := by rw [← Nat.pow_add]
  have c : (5040:Nat) < 2^48 := by norm_num
  rw [this]
  nlinarith

theorem low_lt : pk 769 6 (fun e => mk (N.bl x) e * 2^48 + N.ls x e) < 2^4614 := by
  have := pk_lt (W := 769) (m := 6) (f := fun e => mk (N.bl x) e * 2^48 + N.ls x e)
    (fun i hi => lt_trans (lane_lt ok hx i hi) (Nat.pow_lt_pow_right (by decide) (by decide)))
  simpa using this

theorem kr_eq : kr tr x = pk 769 6 (fun e => mk (N.bl x) e * 2^48 + N.ls x e) := by
  have e : kr tr x = (get tr x : Nat) &&& (2^4614-1 : Nat) := by
    have q : ∀ a : Nat, a = 2^4614-1 → Nat.land (get tr x) a = (get tr x : Nat) &&& (2^4614-1 : Nat) := by rintro a rfl; rfl
    exact q _ (by norm_num)
  rw [e, Nat.and_two_pow_sub_one_eq_mod, ok.rec_eq x hx, recOf, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (low_lt ok hx)]

theorem hi_eq : Nat.shiftRight (get tr x) 4614 = pk 10 6 (N.bl x) + 2^60 * pk 13 5 (N.sc x) := by
  change get tr x >>> 4614 = _
  rw [Nat.shiftRight_eq_div_pow, ok.rec_eq x hx, recOf, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (low_lt ok hx), Nat.zero_add]

theorem bl_pk_lt : pk 10 6 (N.bl x) < 2^60 := by
  have := pk_lt (W := 10) (m := 6) (f := N.bl x) (fun i hi => lt_trans (ok.bl_lt x hx i hi) (by norm_num))
  simpa using this

theorem sc_pk_eq : Nat.shiftRight (get tr x) 4674 = pk 13 5 (N.sc x) := by
  have h := hi_eq ok hx
  change get tr x >>> 4614 = _ at h
  change get tr x >>> 4674 = _
  rw [show 4674 = 4614 + 60 by rfl, Nat.shiftRight_add, h, Nat.shiftRight_eq_div_pow,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (bl_pk_lt ok hx), Nat.zero_add]

theorem bl_at {i : Nat} (hi : i < 6) :
    Nat.land (Nat.shiftRight (Nat.shiftRight (get tr x) 4614) (10*i)) 1023 = N.bl x i := by
  rw [hi_eq ok hx]
  change (_ >>> _) &&& (2^10-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  have d := dig_pk (W := 10) (m := 6) (f := N.bl x) (fun i hi => lt_trans (ok.bl_lt x hx i hi) (by norm_num)) hi
  rw [← d, dig]
  have : (2:Nat)^60 = 2^(10*i) * (2^10 * 2^(50-10*i)) := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  rw [this, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by positivity), Nat.mul_assoc, Nat.add_mul_mod_self_left]

theorem sc_at {j : Nat} (hj : j < 5) :
    Nat.land (Nat.shiftRight (Nat.shiftRight (get tr x) 4674) (13*j)) 8191 = N.sc x j := by
  rw [sc_pk_eq ok hx]
  change (_ >>> _) &&& (2^13-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  exact dig_pk (W := 13) (m := 5) (f := N.sc x) (fun i hi => lt_trans (ok.sc_lt x hx i hi) (by norm_num)) hj

theorem dr_eq (PR : Nat) : dr tr PR x = pk 769 6 (fun e => ps PR (N.bl x) e * 2^13) := by
  unfold dr dr0
  have b0 := bl_at ok hx (i := 0) (by decide)
  have b1 := bl_at ok hx (i := 1) (by decide)
  have b2 := bl_at ok hx (i := 2) (by decide)
  have b3 := bl_at ok hx (i := 3) (by decide)
  have b4 := bl_at ok hx (i := 4) (by decide)
  have b5 := bl_at ok hx (i := 5) (by decide)
  simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul] at b0 b1 b2 b3 b4 b5
  rw [b0, b1, b2, b3, b4, b5]
  have L0 : ∀ i < 6, pk 769 6 (fun e => if i ≤ e then 2^13 else 0) = pk 769 6 (fun e => if i ≤ e then 2^13 else 0) := fun _ _ => rfl
  have f : (fun e => ps PR (N.bl x) e * 2^13) = fun e => ps PR (N.bl x) e * 2^13 := rfl
  have s : ∀ a b, Nat.add a b = a + b := fun _ _ => rfl
  have m : ∀ a b, Nat.mul a b = a * b := fun _ _ => rfl
  simp only [s, m, pk, ps]
  generalize pr PR (N.bl x 0) = p0
  generalize pr PR (N.bl x 1) = p1
  generalize pr PR (N.bl x 2) = p2
  generalize pr PR (N.bl x 3) = p3
  generalize pr PR (N.bl x 4) = p4
  generalize pr PR (N.bl x 5) = p5
  norm_num
  ring

theorem five_eq (f : Nat → Nat) (g : Nat → Nat → Nat) (h : ∀ j < 5, f (N.sc x j) = pk 769 6 (g j)) :
    five tr f x = pk 769 30 (fun i => g (i/6) (i%6)) := by
  unfold five five0
  have b0 := sc_at ok hx (j := 0) (by decide)
  have b1 := sc_at ok hx (j := 1) (by decide)
  have b2 := sc_at ok hx (j := 2) (by decide)
  have b3 := sc_at ok hx (j := 3) (by decide)
  have b4 := sc_at ok hx (j := 4) (by decide)
  simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul] at b0 b1 b2 b3 b4
  simp only [ev_eq]
  rw [b0, b1, b2, b3, b4, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)]
  have sl : ∀ a b, Nat.shiftLeft a b = 2^b * a := fun a b => by
    change a <<< b = _; rw [Nat.shiftLeft_eq, Nat.mul_comm]
  have s : ∀ a b, Nat.add a b = a + b := fun _ _ => rfl
  simp only [sl, s]
  have piece : ∀ j, pk 769 6 (fun i => g ((6*j+i)/6) ((6*j+i)%6)) = pk 769 6 (g j) := by
    intro j
    apply pk_congr
    intro i hi
    rw [show (6*j+i)/6 = j by omega, show (6*j+i)%6 = i by omega]
  rw [show (30:Nat) = 6 + (6 + (6 + (6 + 6))) by rfl, pk_cat, pk_cat, pk_cat, pk_cat]
  have p0 := piece 0
  have p1 := piece 1
  have p2 := piece 2
  have p3 := piece 3
  have p4 := piece 4
  simp only [← Nat.add_assoc, Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceMul, Nat.reduceAdd] at p0 p1 p2 p3 p4 ⊢
  rw [p0, p1, p2, p3, p4]
  simp only [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add, Nat.reduceMul, Nat.reduceAdd, Nat.pow_zero, Nat.one_mul, Nat.add_assoc]

end rows
/-! ### Constants -/
theorem O30_eq : O30 = pk 769 30 (fun _ => 1) := by decide +kernel
theorem O31_eq : O31 = pk 769 31 (fun _ => 1) := by decide +kernel
theorem H31_eq : H31 = pk 769 31 (fun _ => 2^768) := by decide +kernel
theorem cM_eq : cM = pk 769 31 (fun _ => 16383 * 2^13) := by decide +kernel
theorem cF_eq : cF = pk 769 30 (fun _ => (2^720-1) * 2^48) := by decide +kernel
theorem cL_eq : cL = 2^(769*30) * 8192 := by decide +kernel
theorem cB_eq : cB = 2^(769*30) := by decide +kernel
theorem cE_eq : cE = pk 769 30 (fun _ => 2^28) := by decide +kernel
theorem cH_eq : cH = pk 769 30 (fun i => (5 - i%6) * 2^28) := by decide +kernel

theorem pk_top (f : Nat → Nat) (a : Nat) :
    pk 769 30 f + 2^(769*30) * a = pk 769 31 (fun i => if i < 30 then f i else a) := by
  rw [show (31:Nat) = 30 + 1 by rfl, pk_cat]
  rw [pk_congr (W := 769) (m := 30) (f := fun i => if i < 30 then f i else a) (g := f) (fun i hi => if_pos hi)]
  simp [pk]

theorem pk_one (c m : Nat) : c * pk 769 m (fun _ => 1) = pk 769 m (fun _ => c) := by
  rw [← pk_mul]; simp

/-- A state of the search. -/
structure State where
  used : Nat
  u : Nat
  z : Nat
  y : Nat

def State.code (s : State) : Nat := s.used * 2^48 + s.u * 2^28 + (8191 - s.z) * 2^13 + s.y

structure State.Fits (s : State) : Prop where
  used : s.used < 2^720
  u : s.u < 2^20
  z : s.z ≤ 8191
  y : s.y < 5040

theorem split_low (a b c : Nat) (hb : b < 2^14) (hc : c < 2^13) (m : Nat) (used : Nat) (ha : a < 2^20) :
    (used * 2^48 + a * 2^28 + b * 2^13 + c) &&& (m * 2^48 + 16383 * 2^13) = (used &&& m) * 2^48 + b * 2^13 := by
  have e1 : used * 2^48 + a * 2^28 + b * 2^13 + c = (c + 2^13 * (b + 2^14 * (2 * a))) + 2^48 * used := by ring
  have e2 : m * 2^48 + 16383 * 2^13 = (0 + 2^13 * (16383 + 2^14 * 0)) + 2^48 * m := by ring
  rw [e1, e2, land_split (by omega) (by omega), land_split hc (by omega), land_split hb (by omega)]
  have : b &&& 16383 = b := by
    rw [show (16383:Nat) = 2^14-1 by rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hb]
  rw [this]
  simp
  ring

/-- the test numbers of a word -/
theorem xM_eq {tr : T} {N : Net} (ok : Tab tr N) {x : Nat} (hx : x < 5040) :
    xM tr x = pk 769 31 (fun i => (if i < 30 then mk (N.bl (N.sc x (i/6))) (i%6) else 0) * 2^48 + 16383 * 2^13) := by
  unfold xM
  have s := ok.sc_lt x hx
  rw [five_eq ok hx (kr tr) _ (fun j hj => kr_eq ok (s j hj)), cF_eq, cM_eq]
  have ch : ∀ a b c : Nat, Nat.add (Nat.land a b) c = (a &&& b) + c := fun _ _ _ => rfl
  rw [ch, pk_land]
  · have z : ∀ N, N = N + 2^(769*30) * 0 := by intro N; simp
    rw [z (pk 769 30 _), pk_top, ← pk_add]
    apply pk_congr
    intro i hi
    try dsimp only
    by_cases h : i < 30
    · rw [if_pos h, if_pos h]
      congr 1
      have hj : i/6 < 5 := by omega
      have he : i%6 < 6 := by omega
      set y := N.sc x (i/6)
      have l := ok.ls_lt y (s _ hj) _ he
      have m := mk_lt (bl := N.bl y) (e := i%6) (fun k hk => ok.bl_lt y (s _ hj) k (by omega))
      have e1 : mk (N.bl y) (i%6) * 2^48 + N.ls y (i%6) = N.ls y (i%6) + 2^48 * mk (N.bl y) (i%6) := by ring
      have e2 : (2^720-1) * 2^48 = 0 + 2^48 * (2^720-1) := by ring
      rw [e1, e2, land_split (by omega) (by omega), Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt m]
      simp
      ring
    · rw [if_neg h, if_neg h]; simp
  · intro i hi
    exact lt_trans (lane_lt ok (s _ (by omega)) _ (by omega)) (Nat.pow_lt_pow_right (by decide) (by decide))
  · intro i hi
    norm_num

theorem xC_eq {tr : T} {N : Net} (ok : Tab tr N) {x : Nat} (hx : x < 5040) (PR kap G : Nat) :
    xC tr PR (cC kap G) x = pk 769 31 (fun i => 2^768 + (if i < 30 then 8190 - kap + ps PR (N.bl (N.sc x (i/6))) (i%6) else 8190 - G) * 2^13) := by
  unfold xC cC
  have s := ok.sc_lt x hx
  rw [five_eq ok hx (dr tr PR) _ (fun j hj => dr_eq ok (s j hj) PR), O30_eq, cB_eq]
  change _ + ((_ * (_ + (8190 - kap) * 8192)) + _ * (_ + (8190 - G) * 8192)) = _
  rw [Nat.mul_comm (pk 769 30 _) _, pk_one, pk_top]
  have z : ∀ N, N = N + 2^(769*30) * 0 := by intro N; simp
  rw [z (pk 769 30 _), pk_top, ← pk_add]
  apply pk_congr
  intro i hi
  dsimp only
  have t : (2:Nat)^13 = 8192 := by norm_num
  by_cases h : i < 30
  · rw [if_pos h, if_pos h, if_pos h, t]
    set q := ps PR (N.bl (N.sc x (i/6))) (i%6)
    set r := 8190 - kap
    norm_num
    ring
  · rw [if_neg h, if_neg h, if_neg h, t]
    set r := 8190 - G
    norm_num

/-- the moves of the counter: `a` up, `d` down in lane `e` -/
structure Moves (P D kap : Nat) (a d : Nat → Nat) : Prop where
  up : P = pk 769 30 (fun i => a (i%6) * 2^28)
  dn : D = pk 769 30 (fun i => d (i%6) * 2^28)
  lt : ∀ e < 6, d e < 2^19

theorem xK_eq {tr : T} {N : Net} (ok : Tab tr N) {x : Nat} (hx : x < 5040) (PR : Nat) {kap P D : Nat} {a d : Nat → Nat}
    (mv : Moves P D kap a d) :
    xK tr PR (cP kap P) D x = pk 769 31 (fun i => if i < 30 then
      (mk (N.bl (N.sc x (i/6))) (i%6) * 2^48 + N.ls (N.sc x (i/6)) (i%6) + kap * 2^13 + a (i%6) * 2^28) -
        (ps PR (N.bl (N.sc x (i/6))) (i%6) * 2^13 + x + d (i%6) * 2^28) else 8192 - x) := by
  unfold xK cP
  have s := ok.sc_lt x hx
  rw [five_eq ok hx (dr tr PR) _ (fun j hj => dr_eq ok (s j hj) PR), five_eq ok hx (kr tr) _ (fun j hj => kr_eq ok (s j hj)),
    O30_eq, O31_eq, cL_eq, mv.up, mv.dn]
  change (_ + ((_ * (kap * 8192) + _) + _)) - ((_ + x * _) + _) = _
  rw [Nat.mul_comm (pk 769 30 _) _, pk_one, pk_one]
  have z : ∀ N, N = N + 2^(769*30) * 0 := by intro N; simp
  rw [z (pk 769 30 fun i => ps _ _ _ * _), z (pk 769 30 fun i => d _ * _), pk_top, pk_top, ← pk_add, ← pk_add,
    ← pk_add, ← Nat.add_assoc, ← pk_add, pk_top, ← pk_sub]
  · apply pk_congr
    intro i hi
    try dsimp only
    by_cases h : i < 30
    · simp only [if_pos h, Nat.add_assoc, show (8192:Nat) = 2^13 by rfl]
    · simp only [if_neg h]; omega
  · intro i hi
    try dsimp only
    by_cases h : i < 30
    · simp only [if_pos h]
      have b1 := ps_le PR (N.bl (N.sc x (i/6))) (i%6)
      have b2 := mk_pos (N.bl (N.sc x (i/6))) (i%6)
      have b3 := mv.lt (i%6) (by omega)
      have b4 : i%6 < 6 := by omega
      norm_num at b3 ⊢
      omega
    · simp only [if_neg h]; omega

attribute [local irreducible] pk

/-! ### One step -/
/-- what the check is about -/
structure Rule where
  PR : Nat
  kap : Nat
  G : Nat
  a : Nat → Nat
  d : Nat → Nat
  al : Nat → Nat → Bool
  fl : Nat → Bool

def nextS (N : Net) (r : Rule) (s : State) (k e : Nat) : State :=
  ⟨s.used + mk (N.bl (N.sc s.y k)) e, s.u + r.a e - r.d e, s.z + ps r.PR (N.bl (N.sc s.y k)) e - r.kap, N.ls (N.sc s.y k) e⟩

def Allowed (N : Net) (r : Rule) (s : State) (k e : Nat) : Prop :=
  s.used &&& mk (N.bl (N.sc s.y k)) e = 0 ∧ r.kap < s.z + ps r.PR (N.bl (N.sc s.y k)) e ∧
    s.z + ps r.PR (N.bl (N.sc s.y k)) e ≤ r.kap + 8191 ∧ r.al s.u e = true

/-- No walk from this state goes wrong. -/
inductive Good (N : Net) (r : Rule) : State → Prop
  | mk (s : State) (here : r.fl s.u = true → s.z ≤ r.G)
      (next : ∀ k < 5, ∀ e < 6, Allowed N r s k e → Good N r (nextS N r s k e)) : Good N r s

/-- The filter keeps every row that the rule allows. -/
structure FiltOK (r : Rule) (flt : Nat → Nat → Nat) : Prop where
  row : ∀ s : State, s.Fits → ∀ p k e, k < 5 → e < 6 → p.testBit (6*k+e) = true → r.al s.u e = true → (flt p s.code).testBit (6*k+e) = true
  top : ∀ s : State, s.Fits → ∀ p, p.testBit 30 = true → r.fl s.u = true → (flt p s.code).testBit 30 = true
  le : ∀ p S, p < 2^31 → flt p S < 2^31

theorem pat_eq {S : Nat} {m : Nat → Nat} {c : Nat → Nat} (hS : S < 2^768) (hm : ∀ i < 31, m i < 2^768) (hc : ∀ i < 31, c i < 2^768)
    (M C : Nat) (eM : M = pk 769 31 m) (eC : C = pk 769 31 (fun i => 2^768 + c i)) :
    pat M C S = pk 1 31 (fun i => (2^768 + c i - (S &&& m i)) / 2^768) := by
  unfold pat
  have w : (2:Nat)^769 = 2^768 * 2 := by rw [← Nat.pow_succ]
  have c1 : ∀ X : Nat, Nat.mod X 4294967295 = X % 4294967295 := fun _ => rfl
  have c2 : ∀ X Y : Nat, Nat.land X Y = X &&& Y := fun _ _ => rfl
  have c3 : ∀ X Y : Nat, Nat.sub X Y = X - Y := fun _ _ => rfl
  have c4 : ∀ X Y : Nat, Nat.mul X Y = X * Y := fun _ _ => rfl
  have c5 : (4294967295:Nat) = 2^32-1 := by norm_num
  rw [eM, eC, c1, c2, c2, c3, c4, c5, O31_eq, H31_eq, pk_one, pk_land, ← pk_sub, pk_land, ← flags (le_refl _)]
  · refine congrArg (fun X => X % (2^32-1)) (pk_congr ?_)
    intro i hi
    have b : 2^768 + c i - (S &&& m i) < 2^768 * 2 := by have := hc i hi; omega
    generalize 2^768 + c i - (S &&& m i) = X at *
    have : X = X % 2^768 + 2^768 * (X / 2^768) := (Nat.mod_add_div X _).symm
    have e : X &&& 2^768 = (X % 2^768 + 2^768 * (X / 2^768)) &&& (0 + 2^768 * 1) := by rw [← this]; simp
    have p : 0 < 2^768 := by positivity
    rw [e, land_split (Nat.mod_lt _ p) p]
    have q : X / 2^768 < 2 := Nat.div_lt_of_lt_mul b
    have : X / 2^768 = 0 ∨ X / 2^768 = 1 := by omega
    rcases this with h|h <;> rw [h] <;> simp
  · intro i hi
    have := hc i hi
    have : (2^768 + c i - (S &&& m i)) / 2^768 < 2 := Nat.div_lt_of_lt_mul (by omega)
    omega
  · intro i hi; have := hc i hi; rw [w]; omega
  · intro i hi; rw [w]; omega
  · intro i hi
    have : S &&& m i ≤ S := Nat.and_le_left
    have := hc i hi
    omega
  · intro i hi; rw [w]; omega
  · intro i hi; have := hm i hi; rw [w]; omega

theorem State.code_lt {s : State} (h : s.Fits) : s.code < 2^768 := by
  have := h.used; have := h.u; have := h.y
  have e : (2:Nat)^768 = 2^720 * 2^48 := by rw [← Nat.pow_add]
  unfold State.code
  rw [e]
  norm_num at *
  omega

theorem State.code_y {s : State} (h : s.Fits) : s.code % 8192 = s.y := by
  have := h.y
  unfold State.code
  norm_num
  omega

end N7
