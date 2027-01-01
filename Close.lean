import Walk
import PricedCut

/-! A counter-example in normal form: one chain is cut at its last minimum. -/
namespace N7
open SuperpermLowerBounds Hunter PreimageChain IntervalBound
set_option linter.deprecated false

noncomputable def renameRow (f : Relabelling 7) (x : R) : R := ⟨relabelV f x.entry, x.len⟩

section
variable (f : Relabelling 7)
theorem move_iter (i : Nat) (v : Vtx 7) :
    relabelV f (tau2V^[i] v) = tau2V^[i] (relabelV f v) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      relabelV_tau2V (by decide),ih]

theorem move_entries (L : List R) :
    rowsEntries (L.map (renameRow f)) = (rowsEntries L).map (relabelV f) := by
  simp only [rowsEntries,List.flatMap_map,List.map_flatMap,NRow.entries,
    renameRow,List.map_map,Function.comp_def,move_iter]

theorem move_edge (x y : R) : edge (renameRow f x) (renameRow f y) = edge x y := by
  have e : (renameRow f x).exit = relabelV f x.exit := by
    simp only [NRow.exit,renameRow,relabelV_sigmaInv,move_iter]
  unfold edge
  rw [e]
  exact ew_relabelV f _ _

theorem move_seams (L : List R) :
    seams edge (L.map (renameRow f)) = seams edge L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      rw [List.map_cons,List.map_cons,seams,seams,move_edge]
      rw [List.map_cons] at ih
      rw [ih]


end

theorem undo_rename (f : Relabelling 7) :
    ∃ g : R → R, (∀ x, renameRow f (g x) = x) ∧ (∀ x, g (renameRow f x) = x) := by
  classical
  have inj : Function.Injective (relabelV f) := by
    intro x y e
    apply Subtype.ext
    exact List.map_injective_iff.mpr f.inj (congrArg Subtype.val e)
  let equiv := Equiv.ofBijective (relabelV f) (Finite.injective_iff_bijective.mp inj)
  refine ⟨fun x => ⟨equiv.symm x.entry,x.len⟩,?_,?_⟩
  · rintro ⟨v,n⟩
    exact congrArg (fun w => (⟨w,n⟩ : R)) (equiv.apply_symm_apply v)
  · rintro ⟨v,n⟩
    exact congrArg (fun w => (⟨w,n⟩ : R)) (equiv.symm_apply_apply v)


/-- Total gain form of the counter-example inequality. -/
theorem counter_gain {M : Nat} {F : List (List R)} {reps : List (Vtx 7)} (h : Counter M F reps)
    (g : Vtx 7 → Int) (hg : BlockPrice g) (κ : Int)
    (fair : Fair Solo Pair (fun x => (x.entries.map g).sum) κ) :
    (reps.map g).sum + κ * (F.flatten.length + F.length - M) ≤
      total (fun x => (x.entries.map g).sum) F.flatten := by
  have e : worth 0 g = fun x => (x.entries.map g).sum := by
    funext x; simp [worth]
  have z := h.value (-κ) 0 g hg (by rw [e]; simpa using fair)
  rw [e] at z
  simp only [useCount] at z
  push_cast at z
  have : κ * ((F.flatten.length:Int) + F.length - M) =
    κ * ((F.flatten.length:Int) + F.length) - κ * M := by ring
  rw [this]
  linarith

theorem total_cat (f : R → Int) (F : List (List R)) (κ : Int) :
    total f F.flatten - κ * F.flatten.length = (F.map fun x => total' (fun y => -κ + f y) x).sum := by
  induction F with
  | nil => simp [total]
  | cons x t ih =>
    have e : ∀ L : List R, total' (fun y => -κ + f y) L = total f L - κ * L.length := by
      intro L
      induction L with
      | nil => simp [total', total]
      | cons y s i =>
        simp only [total', total, List.map_cons, List.sum_cons, List.length_cons] at i ⊢
        rw [i]; push_cast; ring
    rw [List.flatten_cons, List.map_cons, List.sum_cons, ← ih, e]
    simp only [total, List.map_append, List.sum_append, List.length_append]
    push_cast; ring

/-- In score form: the chains together reach the target. -/
theorem counter_score {M : Nat} {F : List (List R)} {reps : List (Vtx 7)} (h : Counter M F reps)
    (g : Vtx 7 → Int) (hg : BlockPrice g) (κ : Int)
    (fair : Fair Solo Pair (fun x => (x.entries.map g).sum) κ) :
    (reps.map g).sum + κ * (F.length - M) ≤
      (F.map fun x => total' (fun y => -κ + (y.entries.map g).sum) x).sum := by
  have a := counter_gain h g hg κ fair
  rw [← total_cat (fun x => (x.entries.map g).sum) F κ]
  have : κ * ((F.flatten.length:Int) + F.length - M) =
    κ * (F.length - M) + κ * F.flatten.length := by ring
  rw [this] at a
  linarith

theorem rename_entries (f : Relabelling 7) (x : R) :
    (renameRow f x).entries = x.entries.map (relabelV f) := by
  simp only [NRow.entries, renameRow, List.map_map, Function.comp_def, move_iter]

theorem counter_rename {M : Nat} {F : List (List R)} {reps : List (Vtx 7)} (d : reps.Pairwise apart)
    (cov : ∀ v : Vtx 7, ∃ e ∈ reps, (v : List ℕ) ~r (e : List ℕ))
    (h : Counter M F reps) (f : Relabelling 7) : Counter M (F.map (List.map (renameRow f))) reps := by
  have fl : (F.map (List.map (renameRow f))).flatten = F.flatten.map (renameRow f) :=
    (List.map_flatten ..).symm
  obtain ⟨inv,right,_⟩ := undo_rename f
  constructor
  · rw [fl, move_entries]
    exact h.distinct.map _ (fun x y a k => a ((relabelV_isRotated_iff f x y).mp k))
  · rw [fl]
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact h.lens y hy
  · intro L hL
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hL
    have g := h.links l hl
    exact ⟨fun e => g.1 (List.map_eq_nil_iff.mp e), by rw [move_seams]; exact g.2⟩
  · have := h.uses
    simpa only [useCount, fl, List.length_map] using this
  · intro a b p hp fair
    have hp' : BlockPrice (fun v => p (relabelV f v)) := fun x y r =>
      hp _ _ ((relabelV_isRotated_iff f x y).mpr r)
    have w : ∀ x, worth b (fun v => p (relabelV f v)) x = worth b p (renameRow f x) := by
      intro x
      unfold worth
      rw [rename_entries, List.map_map]
      rfl
    have z := h.value a b _ hp' ⟨fair.1, fun x hx => by rw [w]; exact fair.2.1 _ hx,
      fun x y hx => by
        rw [w, w]
        refine fair.2.2 _ _ ⟨hx.1,?_⟩
        change relabelV f y.entry = tau2V^[5-y.len] (relabelV f x.entry)
        rw [← move_iter, hx.2]⟩
    have s : (reps.map (fun v => p (relabelV f v))).sum = (reps.map p).sum := by
      have := sums_eq p hp (reps.map (relabelV f)) reps
        (d.map _ (fun x y a k => a ((relabelV_isRotated_iff f x y).mp k))) d
        (fun a _ => cov a)
        (fun b _ => by
          have e : relabelV f (inv ⟨b,1⟩).entry = b := congrArg NRow.entry (right ⟨b,1⟩)
          obtain ⟨r,hr,k⟩ := cov (inv ⟨b,1⟩).entry
          refine ⟨relabelV f r, List.mem_map_of_mem hr,?_⟩
          have := (relabelV_isRotated_iff f _ _).mpr k
          rwa [e] at this)
      rw [List.map_map] at this
      exact this
    have t : total (worth b (fun v => p (relabelV f v))) F.flatten =
        total (worth b p) (F.map (List.map (renameRow f))).flatten := by
      rw [fl]
      simp only [total, List.map_map]
      congr 1
      apply List.map_congr_left
      intro x _
      exact w x
    rw [s, t] at z
    simpa only [useCount, fl, List.length_map] using z

/-- Unpriced score of a row. -/
def plain (A B : Int) (x : R) : Int := A - B * (6 - (x.len:Int))

/-- A counter-example in normal form: one chain is cut at its last minimum, and the part after it
starts with the row of the identity. -/
structure Start (F : List (List R)) (A B S : Int) (pre P : List R) : Prop where
  mem : ∃ X Y, F = X ++ (pre ++ P) :: Y
  head : ∃ t, P = (⟨idVtx 7,6⟩ : R) :: t
  up : ∀ a b, P = a ++ b → a ≠ [] → 0 < total' (plain A B) a
  down : ∀ a b, pre = a ++ b → total' (plain A B) b ≤ 0
  big : S ≤ F.length * total' (plain A B) P

theorem some_large {F : List (List R)} (f : List R → Int) (ne : F ≠ []) :
    ∃ x ∈ F, (F.map f).sum ≤ F.length * f x := by
  by_contra! no
  have : ∀ G : List (List R), (∀ x ∈ G, (F.map f).sum > F.length * f x) → G ≠ [] →
      F.length * (G.map f).sum < G.length * (F.map f).sum := by
    intro G
    induction G with
    | nil => intro _ h; exact (h rfl).elim
    | cons x t ih =>
      intro h _
      have hx := h x (by simp)
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      push_cast
      rw [mul_add, add_mul, one_mul]
      by_cases e : t = []
      · subst e; simpa using hx
      · have := ih (fun y hy => h y (by simp [hy])) e
        linarith
  exact lt_irrefl _ (this F (fun x hx => no x hx) ne)

theorem start_exists {M : Nat} {F : List (List R)} {reps : List (Vtx 7)} (d : reps.Pairwise apart)
    (cov : ∀ v : Vtx 7, ∃ e ∈ reps, (v : List ℕ) ~r (e : List ℕ)) (len : reps.length = 720)
    (h : Counter M F reps) {A B : Int} (ha : 0 < A) (hab : A < B)
    (pos : 0 < 720 * B + (6*B-A) * (F.length - M)) :
    ∃ K pre P, Counter M K reps ∧ K.length = F.length ∧
      Start K A B (720 * B + (6*B-A) * (F.length - M)) pre P := by
  have fair : Fair Solo Pair (fun x : R => (x.entries.map (fun _ => B)).sum) (6*B-A) := by
    have e : ∀ x : R, (x.entries.map (fun _ => B)).sum = x.len * B := by
      intro x; simp [NRow.entries]
    refine ⟨by omega,?_,?_⟩
    · intro x hx
      dsimp only
      rw [e]
      have : (x.len:Int) ≤ 5 := by exact_mod_cast hx
      nlinarith
    · intro x y hx
      dsimp only
      rw [e, e]
      have : (x.len:Int) + y.len ≤ 5 := by exact_mod_cast hx.1
      nlinarith
  have s := counter_score h (fun _ => B) (fun _ _ _ => rfl) _ fair
  have e1 : (reps.map fun _ => B).sum = 720 * B := by
    rw [List.map_const', List.sum_replicate, len, nsmul_eq_mul]; norm_cast
  have e2 : (fun y : R => -(6*B-A) + (y.entries.map (fun _ => B)).sum) = plain A B := by
    funext y
    simp only [plain, NRow.entries, List.map_map, Function.comp_def, List.map_const', List.sum_replicate,
      List.length_range, nsmul_eq_mul]
    ring
  rw [e1, e2] at s
  have ne : F ≠ [] := by
    rintro rfl
    simp at s pos
    omega
  obtain ⟨x,hx,bx⟩ := some_large (fun x => total' (plain A B) x) ne
  obtain ⟨u,v,e,le,up,dn⟩ := last_minimum (x.map (plain A B))
  obtain ⟨pre,P,rfl,rfl,rfl⟩ := List.map_eq_append_iff.mp e
  have big : 720 * B + (6*B-A) * (F.length - M) ≤ F.length * total' (plain A B) P := by
    have : total' (plain A B) (pre ++ P) ≤ total' (plain A B) P := le
    have : (F.length:Int) * total' (plain A B) (pre ++ P) ≤ F.length * total' (plain A B) P :=
      mul_le_mul_of_nonneg_left this (Int.natCast_nonneg _)
    linarith
  have up' : ∀ a b, P = a ++ b → a ≠ [] → 0 < total' (plain A B) a := by
    intro a b hab ne
    exact up (a.map _) (b.map _) (by rw [hab, List.map_append]) (by simpa using ne)
  cases P with
  | nil => simp [total'] at big; omega
  | cons y t =>
    have ly := h.lens y (List.mem_flatten.mpr ⟨_,hx,by simp⟩)
    have full : y.len = 6 := by
      have := up' [y] t rfl (by simp)
      simp only [total', plain, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero] at this
      by_contra! short
      have : (y.len:Int) ≤ 5 := by omega
      nlinarith
    let f := normRelabelling y.entry
    have pl : ∀ L : List R, total' (plain A B) (L.map (renameRow f)) = total' (plain A B) L := by
      intro L; simp only [total', List.map_map]; rfl
    refine ⟨F.map (List.map (renameRow f)), pre.map (renameRow f), (y::t).map (renameRow f),
      counter_rename d cov h f, by simp, ?_⟩
    constructor
    · obtain ⟨X,Y,e⟩ := List.append_of_mem hx
      exact ⟨X.map (List.map (renameRow f)), Y.map (List.map (renameRow f)), by rw [e]; simp⟩
    · refine ⟨t.map (renameRow f),?_⟩
      have a : renameRow f y = (⟨idVtx 7,6⟩ : R) := by
        unfold renameRow
        rw [relabelV_normRelabelling, full]
      rw [List.map_cons, a]
    · intro a b hab ne
      obtain ⟨a',b',e,rfl,rfl⟩ := List.map_eq_append_iff.mp hab
      rw [pl]
      exact up' a' b' e (by simpa using ne)
    · intro a b hab
      obtain ⟨a',b',e,rfl,rfl⟩ := List.map_eq_append_iff.mp hab
      rw [pl]
      exact dn (a'.map _) (b'.map _) (by rw [e, List.map_append])
    · rw [pl, List.length_map]
      exact big

end N7
