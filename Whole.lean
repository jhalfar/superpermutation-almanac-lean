import Step

/-! The whole search in `Raw`. -/
namespace N7
set_option exponentiation.threshold 40000
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
attribute [local irreducible] pk child pat xK xC xM cP cC

/-! ### The search -/
section srch
variable (K C M : Nat → Nat) (flt : Nat → Nat → Nat)

theorem st_zero {r : Nat → Nat → Bool → Nat → Bool} {k : Bool} {S y : Nat} (h : flt (pat (M y) (C y) S) S = 0) :
    st K C M flt r k S y = k := by unfold st; rw [h]; rfl
theorem st_succ {r : Nat → Nat → Bool → Nat → Bool} {k : Bool} {S y m : Nat} (h : flt (pat (M y) (C y) S) S = m+1) :
    st K C M flt r k S y = r (K y) S k (m+1) := by unfold st; rw [h]

theorem st_k {r : Nat → Nat → Bool → Nat → Bool} (hr : ∀ K' S k c, r K' S k c = true → k = true)
    {k : Bool} {S y : Nat} (h : st K C M flt r k S y = true) : k = true := by
  cases e : flt (pat (M y) (C y) S) S with
  | zero => rwa [st_zero K C M flt e] at h
  | succ m => rw [st_succ K C M flt e] at h; exact hr _ _ _ _ h

/-- the state's last word must not be 0 -/
def pick (f : Nat → Bool) (c : Nat) : Bool := @Nat.rec (fun _ => Bool) false (fun y _ => f (Nat.succ y)) c
omit K C M flt in
theorem pick_true {f : Nat → Bool} {c : Nat} (h : pick f c = true) : c ≠ 0 ∧ f c = true := by
  cases c with
  | zero => exact absurd h (by simp [pick])
  | succ y => exact ⟨by omega, h⟩

/-- the siblings that are left -/
def sib (r : Nat → Nat → Bool → Nat → Bool) (K' S : Nat) (k : Bool) (c : Nat) : Bool :=
  @Nat.rec (fun _ => Bool) k (fun m _ => r K' S k (Nat.succ m)) c

theorem srch_zero (K' S : Nat) (k : Bool) (c : Nat) : srch K C M flt 0 K' S k c = false := rfl
theorem srch_succ (n K' S : Nat) (k : Bool) (c : Nat) : srch K C M flt (n+1) K' S k c =
    pick (st K C M flt (srch K C M flt n) (sib (srch K C M flt n) K' S k (c - Nat.gcd c 2147483648))
      (child K' S (Nat.gcd c 2147483648))) (child K' S (Nat.gcd c 2147483648) % 8192) := by
  have e : ∀ X : Nat, Nat.land X 8191 = X % 8192 := fun X => by
    change X &&& (2^13-1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
  rw [← e]
  rfl

theorem srch_k {n : Nat} : ∀ K' S k c, srch K C M flt n K' S k c = true → k = true := by
  induction n with
  | zero => intro K' S k c h; rw [srch_zero] at h; contradiction
  | succ n ih =>
    intro K' S k c h
    rw [srch_succ] at h
    have s := st_k K C M flt ih (pick_true h).2
    cases q : c - Nat.gcd c 2147483648 with
    | zero => rw [q] at s; exact s
    | succ m => rw [q] at s; exact ih _ _ _ _ s

theorem node_eq (n S : Nat) (k : Bool) : node K C M flt n S k = pick (st K C M flt (srch K C M flt n) k S) (S % 8192) := by
  have e : ∀ X : Nat, Nat.land X 8191 = X % 8192 := fun X => by
    change X &&& (2^13-1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
  rw [← e]
  rfl
end srch

/-- everything that is needed of the numbers -/
structure Setup (tr : T) (N : Net) (r : Rule) (P D : Nat) (flt : Nat → Nat → Nat) : Prop where
  ok : Tab tr N
  mv : Moves P D r.kap r.a r.d
  kap : r.kap ≤ 4000
  G : r.G ≤ 4000
  ha : ∀ e < 6, r.a e < 2^19
  filt : FiltOK r flt
  safe : ∀ u e, e < 6 → r.al u e = true → r.d e ≤ u + r.a e ∧ u + r.a e < 2^20

/-- the same, seen from outside -/
structure Abs (N : Net) (r : Rule) (KK CC MM : Nat → Nat) (flt : Nat → Nat → Nat) : Prop where
  le : ∀ s : State, s.Fits → flt (pat (MM s.y) (CC s.y) s.code) s.code < 2^31
  row : ∀ s : State, s.Fits → ∀ k e, k < 5 → e < 6 → Allowed N r s k e →
    (flt (pat (MM s.y) (CC s.y) s.code) s.code).testBit (6*k+e) = true
  top : ∀ s : State, s.Fits → r.fl s.u = true → r.G < s.z → (flt (pat (MM s.y) (CC s.y) s.code) s.code).testBit 30 = true
  ctop : ∀ s : State, s.Fits → child (KK s.y) s.code (2^30) % 8192 = 0
  crow : ∀ s : State, s.Fits → ∀ k e, k < 5 → e < 6 → Allowed N r s k e →
    child (KK s.y) s.code (2^(6*k+e)) = (nextS N r s k e).code
  nfits : ∀ s : State, s.Fits → ∀ k e, k < 5 → e < 6 → Allowed N r s k e → (nextS N r s k e).Fits

section main
variable {N : Net} {r : Rule} {KK CC MM : Nat → Nat} {flt : Nat → Nat → Nat} (su : Abs N r KK CC MM flt)
include su

theorem st_good {n : Nat}
    (ih : ∀ s : State, s.Fits → ∀ k c, c ≠ 0 → c < 2^31 →
      srch KK CC MM flt n (KK s.y) s.code k c = true →
      ∀ i < 31, c.testBit i = true → i < 30 ∧ (Allowed N r s (i/6) (i%6) → Good N r (nextS N r s (i/6) (i%6))))
    {s : State} (h : s.Fits) {k : Bool}
    (yes : st KK CC MM flt
      (srch KK CC MM flt n) k s.code s.y = true) : Good N r s := by
  have top := su.top s h
  have row := fun (k e : Nat) (h5 : k < 5) (h6 : e < 6) (al : Allowed N r s k e) => su.row s h k e h5 h6 al
  have le := su.le s h
  cases e : flt (pat (MM s.y) (CC s.y) s.code) s.code with
  | zero =>
    rw [e] at row
    refine Good.mk s ?_ ?_
    · intro f
      by_contra b
      have := top f (by omega)
      rw [e] at this
      simp at this
    · intro k h5 e' h6 al
      have := row k e' h5 h6 al
      simp at this
  | succ m =>
    rw [st_succ _ _ _ _ e] at yes
    rw [e] at row le
    have all := ih s h k (m+1) (by omega) le yes
    refine Good.mk s ?_ ?_
    · intro f
      by_contra b
      have := top f (by omega)
      rw [e] at this
      have := (all 30 (by decide) this).1
      omega
    · intro k h5 e' h6 al
      have := (all (6*k+e') (by omega) (row k e' h5 h6 al)).2
      rw [show (6*k+e')/6 = k by omega, show (6*k+e')%6 = e' by omega] at this
      exact this al

theorem srch_good (n : Nat) : ∀ s : State, s.Fits → ∀ k c, c ≠ 0 → c < 2^31 →
      srch KK CC MM flt n (KK s.y) s.code k c = true →
      ∀ i < 31, c.testBit i = true → i < 30 ∧ (Allowed N r s (i/6) (i%6) → Good N r (nextS N r s (i/6) (i%6))) := by
  induction n with
  | zero => intro s _ k c _ _ h; rw [srch_zero] at h; contradiction
  | succ n ih =>
    intro s h k c h0 hc yes i hi bit
    rw [srch_succ] at yes
    obtain ⟨e,he,g,b,rest⟩ := low_bit h0 hc
    rw [show (2147483648:Nat) = 2^31 by norm_num, g] at yes
    obtain ⟨nz,yes⟩ := pick_true yes
    have he' : e < 30 := by
      by_contra no
      have : e = 30 := by omega
      subst this
      exact nz (su.ctop s h)
    by_cases same : i = e
    · subst same
      refine ⟨he',?_⟩
      intro al
      have c1 := su.crow s h (i/6) (i%6) (by omega) (by omega) al
      rw [Nat.div_add_mod] at c1
      have f := su.nfits s h (i/6) (i%6) (by omega) (by omega) al
      rw [c1, State.code_y f] at yes
      exact st_good su ih f yes
    · have s1 := st_k _ _ _ _ (srch_k _ _ _ _) yes
      have b2 := rest i
      rw [bit] at b2
      simp only [Bool.true_and, decide_eq_true_eq.mpr same] at b2
      cases w : c - 2^e with
      | zero => rw [w] at b2; simp at b2
      | succ m =>
        rw [w] at s1 b2
        exact ih s h k (m+1) (by omega) (by omega) s1 i hi b2

theorem node_abs {n : Nat} {s : State} (h : s.Fits) {k : Bool} (yes : node KK CC MM flt n s.code k = true) :
    k = true ∧ Good N r s := by
  rw [node_eq, State.code_y h] at yes
  have yes := (pick_true yes).2
  exact ⟨st_k _ _ _ _ (srch_k _ _ _ _) yes, st_good su (srch_good su _) h yes⟩

end main

theorem Setup.abs {tr : T} {N : Net} {r : Rule} {P D : Nat} {flt : Nat → Nat → Nat} (su : Setup tr N r P D flt) :
    Abs N r (xK tr r.PR (cP r.kap P) D) (xC tr r.PR (cC r.kap r.G)) (xM tr) flt where
  le s h := su.filt.le _ s.code (pat_lt su.ok su.kap su.G h)
  row s h k e h5 h6 al := su.filt.row s h _ k e h5 h6 (pat_row su.ok su.kap su.G h h5 h6 al.1 al.2.1) al.2.2.2
  top s h f b := su.filt.top s h _ (pat_top su.ok su.kap su.G h b) f
  ctop s h := child_top su.ok su.mv su.kap su.G h su.ha
  crow s h k e h5 h6 al := child_row su.ok su.mv su.kap su.G h su.ha h5 h6 al (su.safe _ _ h6 al.2.2.2).1
  nfits s h k e h5 h6 al := next_fits su.ok su.mv su.kap su.G h h5 h6 al (su.safe _ _ h6 al.2.2.2).2

theorem node_good {tr : T} {N : Net} {r : Rule} {P D : Nat} {flt : Nat → Nat → Nat} (su : Setup tr N r P D flt)
    {n : Nat} {s : State} (h : s.Fits) {k : Bool}
    (yes : node (xK tr r.PR (cP r.kap P) D) (xC tr r.PR (cC r.kap r.G)) (xM tr) flt n s.code k = true) :
    k = true ∧ Good N r s := node_abs su.abs h yes
end N7
