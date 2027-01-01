import Chains

/-!
Chains with block prices. Same cut as in `Chains`, but the accounting holds for every price at once:
`v x` is the value of a row (hole price times width plus the prices of its blocks) and `k` the tariff per use.
-/
namespace IntervalBound

variable {α : Type} (w : α → α → Nat) (Solo : α → Prop) (Pair : α → α → Prop)

def total (v : α → Int) (L : List α) : Int := (L.map v).sum

theorem total_append (v : α → Int) (A B : List α) : total v (A ++ B) = total v A + total v B := by
  simp [total]

/-- A price is fair if no removed end is worth more than the tariff. -/
def Fair (v : α → Int) (k : Int) : Prop :=
  0 ≤ k ∧ (∀ x, Solo x → v x ≤ k) ∧ ∀ x y, Pair x y → v x + v y ≤ k

structure PCut (L : List α) (budget : Nat) (F : List (List α)) : Prop where
  sub : F.flatten.Sublist L
  links : Simple w F
  le : useCount F ≤ budget
  value : ∀ v k, Fair Solo Pair v k →
    total v L + k * (useCount F : Int) ≤ total v F.flatten + k * (budget : Int)

theorem pcombine {L M : List α} {b c : Nat} {F G : List (List α)}
    (h : PCut w Solo Pair L b F) (g : PCut w Solo Pair M c G) :
    PCut w Solo Pair (L ++ M) (b+c) (F ++ G) := by
  have u : useCount (F ++ G) = useCount F + useCount G := by
    simp only [useCount,List.flatten_append,List.length_append]
    omega
  refine ⟨?_,?_,?_,?_⟩
  · rw [List.flatten_append]
    exact h.sub.append g.sub
  · intro A ha
    rcases List.mem_append.mp ha with ha|ha
    · exact h.links A ha
    · exact g.links A ha
  · rw [u]
    exact Nat.add_le_add h.le g.le
  · intro v k f
    have a := h.value v k f
    have b := g.value v k f
    rw [u, List.flatten_append, total_append, total_append]
    simp only [Int.natCast_add, Int.mul_add] at *
    omega

theorem ppaid (L : List α) (lower : ∀ x ∈ seams w L, 3 ≤ x)
    (b : Nat) (room : L.length + excess w L + 1 ≤ b) :
    ∃ F, PCut w Solo Pair L b F := by
  obtain ⟨F,h,g,p⟩ := partition w L lower
  have le : useCount F ≤ b := by unfold useCount;rw [h];omega
  refine ⟨F,⟨by rw [h];exact List.Sublist.refl _,g,le,?_⟩⟩
  intro v k f
  rw [h]
  have := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr le) f.1
  omega

theorem pfree_pair (x y : α) (t : List α) (ends : Pair x y)
    (lower : ∀ m ∈ seams w (x :: (t ++ [y])), 3 ≤ m)
    (b : Nat) (room : (x :: (t ++ [y])).length + excess w (x :: (t ++ [y])) ≤ b) :
    ∃ F, PCut w Solo Pair (x :: (t ++ [y])) b F := by
  have su := (seams_end w y t).trans (seams_tail w x (t ++ [y]))
  have ht : ∀ m ∈ seams w t, 3 ≤ m := fun m hm => lower m (su.subset hm)
  have exp : excess w t ≤ excess w (x :: (t ++ [y])) := excess_sub su
  obtain ⟨F,h,g,p⟩ := partition w t ht
  have le : useCount F + 1 ≤ b := by
    simp only [List.length_cons,List.length_append,List.length_nil] at room
    unfold useCount
    rw [h]
    omega
  refine ⟨F,⟨?_,g,by omega,?_⟩⟩
  · rw [h]
    exact (List.sublist_append_left t [y]).cons x
  · intro v k f
    rw [h]
    have m : total v (x :: (t ++ [y])) = v x + (total v t + v y) := by
      simp [total]
    have e := f.2.2 x y ends
    have := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr le) f.1
    simp only [Int.natCast_add, Int.mul_add] at this
    rw [m]
    omega

theorem pfree_one (x : α) (e : Solo x) (b : Nat) (room : 1 ≤ b) :
    ∃ F, PCut w Solo Pair [x] b F := by
  refine ⟨[],⟨by simp,by simp [Simple],by simp [useCount],?_⟩⟩
  intro v k f
  have := f.2.1 x e
  have := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr room) f.1
  simp [total,useCount]
  omega

theorem pcomponents {β : Type} (rows : β → List α) (price : β → Nat)
    (H : List β) (c : ∀ z ∈ H, ∃ F, PCut w Solo Pair (rows z) (price z) F) :
    ∃ F, PCut w Solo Pair (H.flatMap rows) (H.map price).sum F := by
  induction H with
  | nil => exact ⟨[],⟨by simp, by simp [Simple],by simp [useCount],by simp [total,useCount]⟩⟩
  | cons x t ih =>
    obtain ⟨F,h⟩ := c x (by simp)
    obtain ⟨G,g⟩ := ih (fun z hz => c z (by simp [hz]))
    exact ⟨F ++ G, by simpa using pcombine w Solo Pair h g⟩

def PEnd (L : List α) : Prop :=
  (∀ x, L = [x] → Solo x) ∧ ∀ x y t, L = x :: (t ++ [y]) → Pair x y

theorem pattachment (L : List α) (extra : Nat)
    (lo : ∀ z ∈ seams w L, 3 ≤ z) (geom : extra = 0 → PEnd Solo Pair L) :
    ∃ F, PCut w Solo Pair L (L.length + excess w L + extra) F := by
  by_cases h : extra = 0
  · have g := geom h
    cases L with
    | nil => exact ⟨[],⟨by simp,by simp [Simple],by simp [useCount],by simp [total,useCount,excess,seams,h]⟩⟩
    | cons x rest =>
      by_cases e : rest = []
      · subst rest
        exact pfree_one w Solo Pair x (g.1 _ rfl) _ (by simp; omega)
      have split : ∃ t y, rest = t ++ [y] := by
        have xr := List.reverse_reverse rest
        cases hrev : rest.reverse with
        | nil => rw [hrev] at xr; exact (e xr.symm).elim
        | cons y t =>
          rw [hrev,List.reverse_cons] at xr
          exact ⟨t.reverse,y,xr.symm⟩
      obtain ⟨t,y,rfl⟩ := split
      exact pfree_pair w Solo Pair x y t (g.2 _ _ _ rfl) lo _ (by omega)
  · exact ppaid w Solo Pair L lo _ (by omega)

/-- All chains at once: a family `F` of weight-three chains made of rows of the configuration, with
`rows + chains ≤ N` and the priced inequality for every fair price. -/
theorem pextract {β : Type} (rows : β → List α) (extra : β → Nat)
    (K : List α) (H : List β) (N : Nat)
    (klo : ∀ z ∈ seams w K, 3 ≤ z)
    (hlo : ∀ a ∈ H, ∀ z ∈ seams w (rows a), 3 ≤ z)
    (geom : ∀ a ∈ H, extra a = 0 → PEnd Solo Pair (rows a))
    (cost : K.length + excess w K +
        (H.map fun a => (rows a).length + excess w (rows a) + extra a).sum + 1 ≤ N) :
    ∃ F, PCut w Solo Pair (K ++ H.flatMap rows) N F := by
  obtain ⟨F,h⟩ := ppaid w Solo Pair K klo (K.length + excess w K + 1) (by omega)
  obtain ⟨G,g⟩ := pcomponents w Solo Pair rows
    (fun a => (rows a).length + excess w (rows a) + extra a) H
    (fun a ha => pattachment w Solo Pair (rows a) (extra a) (hlo a ha) (geom a ha))
  have V := pcombine w Solo Pair h g
  refine ⟨F ++ G,V.sub,V.links,Nat.le_trans V.le (by omega),?_⟩
  intro v k f
  have a := V.value v k f
  have b : K.length + excess w K + 1 + (H.map fun a => (rows a).length + excess w (rows a) + extra a).sum ≤ N := by omega
  have := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr b) f.1
  omega

/-- Last minimum. In every list of row scores there is a cut `x = a ++ y` such that all non-empty suffixes of `a`
have sum at most zero, all non-empty prefixes of `y` have positive sum, and `y` has at least the sum of `x`. -/
theorem last_minimum (x : List Int) :
    ∃ a y, x = a ++ y ∧ x.sum ≤ y.sum ∧ Positive y ∧ ∀ c d, a = c ++ d → d.sum ≤ 0 := by
  induction x with
  | nil => exact ⟨[],[],rfl,Int.le_refl _,by intro a b e n; simp at e; exact (n e.1).elim, by
      intro c d e; simp at e; simp [e.2]⟩
  | cons z t ih =>
    obtain ⟨a,y,e,s,p,l⟩ := ih
    by_cases h : z + a.sum ≤ 0
    · refine ⟨z::a,y,by simp [e],by rw [e] at s ⊢; simp at s ⊢; omega,p,?_⟩
      intro c d f
      cases c with
      | nil => simp at f; rw [← f]; simpa using h
      | cons u c' =>
        simp only [List.cons_append,List.cons.injEq] at f
        exact l c' d f.2
    · refine ⟨[],z::t,rfl,Int.le_refl _,?_,by intro c d f; simp at f; simp [f.2]⟩
      -- every prefix of z :: a ++ y is positive
      intro c d f n
      cases c with
      | nil => exact (n rfl).elim
      | cons u c' =>
        simp only [List.cons_append,List.cons.injEq] at f
        obtain ⟨rfl,f⟩ := f
        rw [e] at f
        rw [List.sum_cons]
        rcases List.append_eq_append_iff.mp f with ⟨m,h1,h2⟩|⟨m,h1,h2⟩
        · -- c' = a ++ m
          rw [h1,List.sum_append]
          by_cases hm : m = []
          · subst hm; simp; omega
          · have := p m d h2 hm
            omega
        · -- a = c' ++ m
          have q := l c' m h1
          rw [h1,List.sum_append] at h
          omega

end IntervalBound
