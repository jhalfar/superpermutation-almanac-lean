import LowerBounds.NUpper
import PricedCut

/-!
A covering word on 7 symbols of length at most `5883 + M` gives disjoint weight-three chains of rows (at most six blocks each)
that satisfy the priced inequality for every fair block price at the same time.
-/
namespace N7
open SuperpermLowerBounds Hunter PreimageChain IntervalBound

abbrev R := NRow 7
abbrev H := NHanging 7

noncomputable def edge (x y : R) := ew 7 x.exit y.entry
noncomputable def extra (a : H) := a.w0 + a.w1 - 4

def apart (x y : Vtx 7) := ¬ ((x : List ℕ) ~r (y : List ℕ))
def source (c : NConfig 7) := c.kernel ++ c.hanging.flatMap NHanging.rows

theorem weights (L : List R) : seams edge L = seamWeights L := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b u => rw [seams,seamWeights,ih];rfl

theorem costs (L : List R) : L.length + excess edge L = rowsCost L := by
  unfold excess
  rw [weights]
  rfl

theorem src_entries (c : NConfig 7) :
    (source c).flatMap NRow.entries = c.entries := by
  simp [source,NConfig.entries,rowsEntries,List.flatMap_assoc]

theorem after_last (a : R) (ha : 1 ≤ a.len) :
    tau2V a.lastEntry = tau2V^[a.len] a.entry := by
  unfold NRow.lastEntry
  rw [← Function.iterate_succ_apply' tau2V]
  congr 1
  omega

variable {c : NConfig 7}

theorem source_len (hv : c.Valid) : ∀ x ∈ source c, 1 ≤ x.len ∧ x.len ≤ 6 := by
  obtain ⟨k,h⟩ := hv.len_le (by decide)
  intro x hx
  rcases List.mem_append.mp hx with r|r
  · exact ⟨hv.kernel_len x r,k x r⟩
  · obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp r
    exact ⟨hv.hanging_len a ha x mem,h a ha x mem⟩

theorem free_ends (hv : c.Valid) (h : H) (hh : h ∈ c.hanging)
    (cost : extra h = 0) : (∀ x, h.rows = [x] → x.len ≤ 5) ∧ (∀ x y t, h.rows = x :: (t ++ [y]) → x.len + y.len ≤ 5) := by
  have h₀ := hv.w0_ge h hh
  have h₁ := hv.w1_ge h hh
  unfold extra at cost
  have last (a : R) (e : h.rows.getLast? = some a) (ha : a ∈ h.rows) :
      a.len ≤ 5 := by
    have l := hv.hanging_len h hh a ha
    have u := (hv.len_le (by decide)).2 h hh a ha
    have hnot := (hv.w0_two (by decide) hh e (by omega)).2
    by_contra bad
    have h7 : a.len = 6 := by omega
    rw [after_last a l,h7] at hnot
    have p : tau2V^[6] a.entry = a.entry := tau2V_period (k:=7) (by decide) _
    rw [p] at hnot
    apply hnot
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨h, hh, List.mem_flatMap.mpr ⟨a,ha,a.entry_mem l⟩⟩)
  constructor
  · intro a s
    exact last a (by rw [s]; rfl) (by simp [s])
  · intro a b middle s
    have eb : h.rows.getLast? = some b := List.getLast?_eq_some_iff.mpr ⟨a :: middle,s⟩
    have ea : h.rows.head? = some a := by rw [s];rfl
    have hb : b ∈ h.rows := by simp [s]
    have l := hv.hanging_len h hh b hb
    have u := last b eb hb
    have rel := (hv.free_attachment (by decide) hh eb ea (by omega) (by omega)).2.1
    rw [after_last b l] at rel
    -- If the two arcs overlap, the first row contains the last row's entry.
    by_contra bad
    have j : 5 - b.len < a.len := by omega
    have y : tau2V^[5-b.len] a.entry = b.entry := by
      rw [rel, ← Function.iterate_succ_apply' tau2V, ← Function.iterate_add_apply]
      have e : 5 - b.len + (b.len + 1) = 6 := by omega
      rw [e]
      exact tau2V_period (k:=7) (by decide) _
    have mem : b.entry ∈ a.entries :=
      List.mem_map.mpr ⟨_,List.mem_range.mpr j,y⟩
    have pair := hv.distinct
    rw [NConfig.entries,List.pairwise_append] at pair
    have ph := pair.2.1
    rw [List.pairwise_flatMap] at ph
    have pr := ph.1 h hh
    rw [s,rowsEntries,List.flatMap_cons,List.flatMap_append,List.pairwise_append] at pr
    exact pr.2.2 b.entry mem b.entry
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b,by simp,b.entry_mem l⟩))
      (List.IsRotated.refl _)

/-- One row with a hole. -/
def Solo (a : R) : Prop := a.len ≤ 5
/-- Two rows inside one seven-cycle with a common hole just before the first. -/
def Pair (a b : R) : Prop := a.len + b.len ≤ 5 ∧ b.entry = tau2V^[5 - b.len] a.entry

variable {c : NConfig 7}

theorem ends (hv : c.Valid) (h : H) (hh : h ∈ c.hanging)
    (cost : extra h = 0) : PEnd Solo Pair h.rows := by
  have fe := free_ends hv h hh cost
  have h₀ := hv.w0_ge h hh
  have h₁ := hv.w1_ge h hh
  unfold extra at cost
  refine ⟨fe.1,?_⟩
  intro a b middle s
  have u := fe.2 a b middle s
  have eb : h.rows.getLast? = some b := List.getLast?_eq_some_iff.mpr ⟨a :: middle,s⟩
  have ea : h.rows.head? = some a := by rw [s];rfl
  have hb : b ∈ h.rows := by simp [s]
  have ha : a ∈ h.rows := by simp [s]
  have l := hv.hanging_len h hh b hb
  have la := hv.hanging_len h hh a ha
  have rel := (hv.free_attachment (by decide) hh eb ea (by omega) (by omega)).2.1
  rw [after_last b l] at rel
  refine ⟨u,?_⟩
  rw [rel, ← Function.iterate_succ_apply' tau2V, ← Function.iterate_add_apply]
  have e : 5 - b.len + (b.len + 1) = 6 := by omega
  rw [e]
  exact (tau2V_period (k:=7) (by decide) _).symm

/-- Everything the search needs: disjoint chains, and the priced cut. -/
theorem priced_family (hv : c.Valid) {M : Nat} (hc : c.cost + 1 ≤ M) :
    ∃ F, PCut edge Solo Pair (source c) M F ∧
      (rowsEntries F.flatten).Pairwise apart ∧ (∀ x ∈ F.flatten, 1 ≤ x.len ∧ x.len ≤ 6) := by
  have hcost : c.kernel.length + excess edge c.kernel +
      (c.hanging.map fun a => a.rows.length + excess edge a.rows + extra a).sum + 1 ≤ M := by
    have := hc
    simp only [costs]
    exact hc
  obtain ⟨F,cut⟩ := pextract edge Solo Pair NHanging.rows extra c.kernel c.hanging M
    (by rw [weights]; exact hv.kernel_seams)
    (fun a ha => by rw [weights];exact hv.hanging_seams a ha)
    (ends hv) hcost
  refine ⟨F,cut,?_,fun x hx => source_len hv x (cut.sub.subset hx)⟩
  apply preserve_pairwise NRow.entries cut.sub
  change ((source c).flatMap NRow.entries).Pairwise apart
  rw [src_entries]
  exact hv.distinct

/-- A block price: the same for every rotation of a block. -/
def BlockPrice (p : Vtx 7 → Int) : Prop := ∀ x y : Vtx 7, (x : List ℕ) ~r (y : List ℕ) → p x = p y

/-- Value of a row at hole price `b`, scale `a`: `b * blocks + prices`. -/
noncomputable def worth (b : Int) (p : Vtx 7 → Int) (x : R) : Int := b * x.len + (x.entries.map p).sum

theorem worth_total (b : Int) (p : Vtx 7 → Int) (L : List R) :
    total (worth b p) L = b * (rowsEntries L).length + ((rowsEntries L).map p).sum := by
  induction L with
  | nil => simp [total, rowsEntries]
  | cons x t ih =>
    have h : x.entries.length = x.len := by simp [NRow.entries]
    have e : rowsEntries (x :: t) = x.entries ++ rowsEntries t := by simp [rowsEntries]
    simp only [total] at ih ⊢
    rw [List.map_cons, List.sum_cons, ih, e, List.length_append, List.map_append, List.sum_append, h]
    unfold worth
    push_cast
    ring

/-- Two lists that hold the same blocks, each once, give the same sum. -/
theorem sums_eq (p : Vtx 7 → Int) (hp : BlockPrice p) : ∀ (A B : List (Vtx 7)), A.Pairwise apart → B.Pairwise apart →
      (∀ a ∈ A, ∃ b ∈ B, (a : List ℕ) ~r (b : List ℕ)) → (∀ b ∈ B, ∃ a ∈ A, (b : List ℕ) ~r (a : List ℕ)) →
      (A.map p).sum = (B.map p).sum := by
    intro A
    induction A with
    | nil =>
      intro B _ _ _ g
      cases B with
      | nil => rfl
      | cons b t => obtain ⟨a,ha,_⟩ := g b (by simp); simp at ha
    | cons a t ih =>
      intro B da db f g
      obtain ⟨b,hb,r⟩ := f a (by simp)
      obtain ⟨l,s,rfl⟩ := List.append_of_mem hb
      rw [List.pairwise_cons] at da
      rw [List.pairwise_append] at db
      obtain ⟨dl,ds,dc⟩ := db
      rw [List.pairwise_cons] at ds
      have notb : ∀ x ∈ l ++ s, ¬ ((x : List ℕ) ~r (b : List ℕ)) := by
        intro x hx k
        rcases List.mem_append.mp hx with m|m
        · exact dc x m b (by simp) k
        · exact ds.1 x m k.symm
      have rec' := ih (l ++ s) da.2 (List.pairwise_append.mpr ⟨dl,ds.2,fun x hx y hy => dc x hx y (by simp [hy])⟩)
        (by
          intro x hx
          obtain ⟨y,hy,k⟩ := f x (by simp [hx])
          rcases List.mem_append.mp hy with m|m
          · exact ⟨y,by simp [m],k⟩
          · rcases List.mem_cons.mp m with rfl|m
            · exact (da.1 x hx (r.trans k.symm)).elim
            · exact ⟨y,by simp [m],k⟩)
        (by
          intro y hy
          obtain ⟨x,hx,k⟩ := g y (by
            rcases List.mem_append.mp hy with m|m <;> simp [m])
          rcases List.mem_cons.mp hx with rfl|m
          · exact (notb y hy (k.trans r)).elim
          · exact ⟨x,m,k⟩)
      rw [List.map_cons, List.sum_cons, rec', hp a b r]
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      ring

/-- Sum of a block price over any list that holds every block exactly once is the same. -/
theorem all_blocks (hv : c.Valid) (p : Vtx 7 → Int) (hp : BlockPrice p) (reps : List (Vtx 7))
    (d : reps.Pairwise apart) (cov : ∀ v : Vtx 7, ∃ e ∈ reps, (v : List ℕ) ~r (e : List ℕ)) :
    ((rowsEntries (source c)).map p).sum = (reps.map p).sum := by
  apply sums_eq p hp
  · have := hv.distinct
    rw [← src_entries] at this
    exact this
  · exact d
  · intro a _; exact cov a
  · intro b _
    obtain ⟨e,he,k⟩ := hv.cover b
    rw [← src_entries] at he
    exact ⟨e,he,k⟩

/-- A family of chains as the search sees it. `W p` is the sum of the price over all 720 blocks. -/
structure Counter (M : Nat) (F : List (List R)) (reps : List (Vtx 7)) : Prop where
  distinct : (rowsEntries F.flatten).Pairwise apart
  lens : ∀ x ∈ F.flatten, 1 ≤ x.len ∧ x.len ≤ 6
  links : Simple edge F
  uses : useCount F ≤ M
  /-- at hole price `b` (scale `a`) and block price `p` -/
  value : ∀ (a b : Int) (p : Vtx 7 → Int), BlockPrice p → Fair Solo Pair (worth b p) (6 * b - a) →
    b * 720 + (reps.map p).sum + (6 * b - a) * (useCount F : Int) ≤
      total (worth b p) F.flatten + (6 * b - a) * (M:Int)

theorem lower_conditional (D : Nat) (reps : List (Vtx 7)) (d : reps.Pairwise apart) (len : reps.length = 720)
    (cov : ∀ v : Vtx 7, ∃ e ∈ reps, (v : List ℕ) ~r (e : List ℕ))
    (exclusion : ∀ F, ¬ Counter (121 + D) F reps)
    (word : List (Fin 7)) (covers : SuperpermutationBounds.Covers word) :
    5885 + D ≤ word.length := by
  have h : hpv 7 + D + 1 ≤ word.length := by
    apply covers_length_gt_of_no_stdConfig (by decide) D _ word covers
    intro c hv bound
    have f5 : (7-2).factorial = 120 := by decide
    rw [f5] at bound
    obtain ⟨F,cut,dis,lens⟩ := priced_family (M := 121 + D) hv (by omega)
    refine exclusion F ⟨dis,lens,cut.links,cut.le,?_⟩
    intro a b p hp fair
    have z := cut.value _ _ fair
    rw [worth_total, all_blocks hv p hp reps d cov] at z
    have one := all_blocks hv (fun _ => 1) (fun _ _ _ => rfl) reps d cov
    simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one, len] at one
    rw [one] at z
    simpa using z
  have e : hpv 7 = 5884 := by decide
  omega

end N7
