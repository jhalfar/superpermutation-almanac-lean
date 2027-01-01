import Rules

/-! Searches cut into parts, each a separate evaluation. -/
namespace N7
open SuperpermLowerBounds Hunter PreimageChain IntervalBound
set_option linter.deprecated false

noncomputable section
/-- the state reached from `S` through the lanes in `path` -/
def go (KK : Nat → Nat) : List Nat → Nat → Nat
  | [], S => S
  | i::t, S => ev (child (KK (Nat.land S 8191)) S (Nat.pow 2 i)) fun S' => go KK t S'

/-- the search below the state reached through `path`, only for the first rows marked in `m` -/
def nodeP (KK CC MM : Nat → Nat) (flt : Nat → Nat → Nat) (path : List Nat) (m n S : Nat) : Bool :=
  ev (go KK path S) fun S' => ev (Nat.land S' 8191) fun y => ev (Nat.land (flt (pat (MM y) (CC y) S') S') m) fun p =>
    @Nat.rec (fun _ => Bool) true (fun k _ => srch KK CC MM flt n (KK y) S' true (Nat.succ k)) p
end

def after (N : Net) (r : Rule) : State → List Nat → State
  | s, [] => s
  | s, i::t => after N r (nextS N r s (i/6) (i%6)) t
def Along (N : Net) (r : Rule) : State → List Nat → Prop
  | _, [] => True
  | s, i::t => i < 30 ∧ Allowed N r s (i/6) (i%6) ∧ Along N r (nextS N r s (i/6) (i%6)) t

theorem after_cat (N : Net) (r : Rule) (s : State) (p : List Nat) (i : Nat) :
    after N r s (p ++ [i]) = nextS N r (after N r s p) (i/6) (i%6) := by
  induction p generalizing s with
  | nil => rfl
  | cons a t ih => exact ih _
theorem along_cat {N : Net} {r : Rule} {s : State} {p : List Nat} {i : Nat} (h : Along N r s p) (hi : i < 30)
    (al : Allowed N r (after N r s p) (i/6) (i%6)) : Along N r s (p ++ [i]) := by
  induction p generalizing s with
  | nil => exact ⟨hi,al,trivial⟩
  | cons a t ih => exact ⟨h.1,h.2.1,ih h.2.2 al⟩

theorem low13 (X : Nat) : Nat.land X 8191 = X % 8192 := by
  change X &&& (2^13-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]

section
variable {N : Net} {r : Rule} {KK CC MM : Nat → Nat} {flt : Nat → Nat → Nat} (su : Abs N r KK CC MM flt)
include su

theorem go_ok (p : List Nat) {s : State} (h : s.Fits) (al : Along N r s p) :
    go KK p s.code = (after N r s p).code ∧ (after N r s p).Fits := by
  induction p generalizing s with
  | nil => exact ⟨rfl,h⟩
  | cons i t ih =>
    obtain ⟨hi,a,rest⟩ := al
    have c := su.crow s h (i/6) (i%6) (by omega) (by omega) a
    rw [Nat.div_add_mod] at c
    have f := su.nfits s h (i/6) (i%6) (by omega) (by omega) a
    have e : go KK (i::t) s.code = go KK t (nextS N r s (i/6) (i%6)).code := by
      rw [← c]
      unfold go
      rw [ev_eq, low13, State.code_y h]
      cases t <;> rfl
    rw [e]
    exact ih f rest

/-- a part is right as far as it goes -/
theorem part_ok {p : List Nat} {m n : Nat} {s : State} (h : s.Fits) (al : Along N r s p)
    (yes : nodeP KK CC MM flt p m n s.code = true) :
    (m.testBit 30 = true → r.fl (after N r s p).u = true → (after N r s p).z ≤ r.G) ∧
    ∀ i < 30, m.testBit i = true → Allowed N r (after N r s p) (i/6) (i%6) → Good N r (after N r s (p ++ [i])) := by
  obtain ⟨g,f⟩ := go_ok su p h al
  unfold nodeP at yes
  rw [ev_eq, ev_eq, ev_eq, g, low13, State.code_y f] at yes
  set s' := after N r s p with hs
  have cat := fun i => after_cat N r s p i
  rw [← hs] at cat
  have bits : ∀ i < 31, (Nat.land (flt (pat (MM s'.y) (CC s'.y) s'.code) s'.code) m).testBit i = true →
      i < 30 ∧ (Allowed N r s' (i/6) (i%6) → Good N r (nextS N r s' (i/6) (i%6))) := by
    have le : Nat.land (flt (pat (MM s'.y) (CC s'.y) s'.code) s'.code) m < 2^31 := lt_of_le_of_lt Nat.and_le_left (su.le s' f)
    generalize Nat.land (flt (pat (MM s'.y) (CC s'.y) s'.code) s'.code) m = q at *
    cases q with
    | zero => intro i _ b; simp at b
    | succ q => exact srch_good su n s' f true (q+1) (by omega) le yes
  have land : ∀ a i : Nat, a.testBit i = true → m.testBit i = true → (Nat.land a m).testBit i = true := by
    intro a i ha hm
    change (a &&& m).testBit i = true
    rw [Nat.testBit_and, ha, hm]; rfl
  constructor
  · intro hm fl
    by_contra big
    have := (bits 30 (by decide) (land _ _ (su.top s' f fl (by omega)) hm)).1
    omega
  · intro i hi hm a
    rw [cat]
    have b := su.row s' f (i/6) (i%6) (by omega) (by omega) a
    rw [Nat.div_add_mod] at b
    exact (bits i (by omega) (land _ _ b hm)).2 a

/-- a part and the rows left out of it -/
theorem good_split {p : List Nat} {m n : Nat} {s : State} (h : s.Fits)
    (yes : nodeP KK CC MM flt p m n s.code = true) (kids : List Nat) (all' : all (fun i => or (Nat.testBit m i) (kids.any (Nat.beq i))) 31 = true)
    (top : Nat.testBit m 30 = true)
    (rest : ∀ i ∈ kids, Along N r s (p ++ [i]) → Good N r (after N r s (p ++ [i]))) :
    Along N r s p → Good N r (after N r s p) := by
  intro al
  obtain ⟨a,b⟩ := part_ok su h al yes
  refine Good.mk _ (a top) ?_
  intro k hk e he ok
  have e1 : (6*k+e)/6 = k := by omega
  have e2 : (6*k+e)%6 = e := by omega
  have ok' : Allowed N r (after N r s p) ((6*k+e)/6) ((6*k+e)%6) := by rw [e1, e2]; exact ok
  have goal : Good N r (after N r s (p ++ [6*k+e])) := by
    rcases or_t.mp (all_ok all' (6*k+e) (by omega)) with q|q
    · exact b _ (by omega) q ok'
    · obtain ⟨j,hj,q⟩ := List.any_eq_true.mp q
      have q := beq_t.mp q
      rw [q] at ok' ⊢
      exact rest j hj (along_cat al (by omega) ok')
  rw [after_cat, e1, e2] at goal
  exact goal

end
end N7
