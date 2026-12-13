import Sharp.Mark

open Finset
namespace TwoErasures

open CoefficientTwoPrecision.FiniteRoles Deletion

variable {M k R : ℕ} {β : Type} {q z : Fin k → ℕ}
    {F G : Role k ≃ β} {p t : Vec k} {v : ℤ}

theorem all_ranks {f : Fin k → Fin k → Prop} (l : ∀ i, ∃ j, f i j)
    (r : ∀ j, ∃ i, f i j) (strict : ∀ i j a b, f i j → f a b → (i < a ↔ j < b))
    (i j : Fin k) (e : f i j) : i=j := by
  exact le_antisymm (rank_le l (fun _ _ _ _ m n => (strict _ _ _ _ m n).mp) _ _ e)
    (rank_le (f:=fun a b => f b a) r (fun _ _ _ _ m n => (strict _ _ _ _ m n).mpr) _ _ e)

theorem right_match {i} (diff : F (some i)≠G none) :
    ∃ j, Matches F G i j := by
  by_contra h
  exact diff (unmatched_is_mobile F G i h)

theorem LineUp.same_mobile (e : LineUp q z F G p t v M R) (same : F none=G none)
    (i j) (m : Matches F G i j) : i=j := by
  apply all_ranks (f:=Matches F G) _ _ (fun _ _ _ _ u w => e.order u w) i j m
  · exact fun a => right_match (by rw [←same]; simp)
  · intro b
    obtain ⟨a,h⟩ := right_match (F:=G) (G:=F) (i:=b) (by rw [same]; simp)
    exact ⟨a,Eq.symm h⟩

theorem crossed {F G : Role k ≃ β} (diff : F none≠G none) :
    ∃ i : Fin k, F (some i)=G none := by
  obtain ⟨a,h⟩ := F.surjective (G none)
  cases a
  · exact False.elim (diff h)
  · exact ⟨_,h⟩
section

variable {m : ℕ} {q z : Fin (m+1) → ℕ} {F G : Role (m+1) ≃ β}
    {p t : Vec (m+1)} {a b : Fin (m+1)}

theorem above_surj (ha : F (some a)=G none) (hb : G (some b)=F none) (i : Fin m) :
    ∃ j : Fin m, Matches F G (a.succAbove i) (b.succAbove j) := by
  have ne : F (some (a.succAbove i))≠G none := by
    rw [←ha]
    exact F.injective.ne (fun e => Fin.succAbove_ne a i (Option.some.inj e))
  obtain ⟨u,h⟩ := right_match ne
  have diff : u≠b := by
    rintro rfl
    exact F.injective.ne (by simp) (Eq.trans h hb)
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq diff
  exact ⟨j,h⟩

theorem LineUp.above (e : LineUp q z F G p t v M R)
    (ha : F (some a)=G none) (hb : G (some b)=F none) (i : Fin m) :
    Matches F G (a.succAbove i) (b.succAbove i) := by
  let f := fun u w => Matches F G (a.succAbove u) (b.succAbove w)
  have tot (j : Fin m) : ∃ i, f i j := by
    obtain ⟨l,h⟩ := above_surj hb ha j
    exact ⟨l,Eq.symm h⟩
  have strict (i j l r) (u : f i j) (w : f l r) : i < l ↔ j < r := by
    rw [←(Fin.strictMono_succAbove a).lt_iff_lt,←(Fin.strictMono_succAbove b).lt_iff_lt]
    exact e.order u w
  obtain ⟨j,h⟩ := above_surj ha hb i
  have := all_ranks (f:=f) (above_surj ha hb) tot strict i j h
  exact this.symm ▸ h

theorem LineUp.mark_ok (e : LineUp q z F G p t v M R) (ha : F (some a)=G none)
    (hb : G (some b)=F none) : (a.val=0 ∧ b.val=0) ∨ (0 < a.val ∧ 0 < b.val ∧ |v|≤1) := by
  by_cases aa : a.val=0
  · left
    refine ⟨aa,?_⟩
    by_contra h
    have d : G (some 0)≠F none := by
      rw [←hb]
      exact G.injective.ne (fun hh => h (congrArg Fin.val (Option.some.inj hh).symm))
    obtain ⟨i,u⟩ := right_match d
    have nz := (e.mark i 0 (Eq.symm u)).mpr rfl
    have eq : i=a := Fin.ext (nz.trans aa.symm)
    subst i
    have := G.injective (Eq.trans u ha)
    contradiction
  · right
    have d : F (some 0)≠G none := by
      rw [←ha]
      exact F.injective.ne (fun hh => aa (congrArg Fin.val (Option.some.inj hh).symm))
    obtain ⟨j,u⟩ := right_match d
    have nz := (e.mark 0 j u).mp rfl
    refine ⟨Nat.pos_of_ne_zero aa,?_,e.shift u rfl⟩
    by_contra! h
    have eq : j=b := Fin.ext (nz.trans (Nat.eq_zero_of_le_zero h).symm)
    subst j
    have := F.injective (Eq.trans u hb)
    contradiction

theorem LineUp.same_hole (e : LineUp q z F G p t v M R) (ha : F (some a)=G none)
    (hb : G (some a)=F none) (i j) (u : Matches F G i j) : i=j := by
  have ne : i≠a := by
    rintro rfl
    have := G.injective (Eq.trans (Eq.symm u) ha)
    contradiction
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq ne
  exact matches_target_unique _ _ _ _ _ (e.above ha hb l) u

theorem LineUp.diagonal (e : LineUp q q F G p t v M R)
    (i j) (u : Matches F G i j) : i=j := by
  by_cases d : F none=G none
  · exact e.same_mobile d _ _ u
  obtain ⟨x,hx⟩ := crossed d
  obtain ⟨y,hy⟩ := crossed (Ne.symm d)
  rcases e.mark_ok hx hy with ⟨l,r⟩|⟨_,_,s⟩
  · have eq : x=y := Fin.ext (l.trans r.symm)
    subst y
    exact e.same_hole hx hy _ _ u
  · exact e.self s u
end
end TwoErasures
