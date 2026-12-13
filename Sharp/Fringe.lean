import Sharp.Stage

open Finset

namespace TwoErasures

namespace Census
open Deletion

variable {M w x y j k t N R h d : ℕ}

def fringe (y : ℕ) (b : ℕ) : Finset ℕ :=
  (range 3).biUnion fun i =>
    let z := (2*(y/b/2)+i)*b
    Icc (z-2) (z+2)

def avoid (w y : ℕ) : Finset ℕ :=
  Icc (y-9) (y+9) ∪ (range w).biUnion (fun j => fringe y (2^j))

theorem fringe_small (y b : ℕ) : (fringe y b).card ≤ 15 := by
  apply (card_biUnion_le_card_mul _ _ 5 ?_).trans
  · simp
  intro i _
  rw [Nat.card_Icc]
  omega

theorem avoid_small (w y : ℕ) : (avoid w y).card ≤ 20*(w+1) := by
  apply (card_union_le _ _).trans
  have h := card_biUnion_le_card_mul (range w) (fun j => fringe y (2^j)) 15 (fun _ _ => fringe_small _ _)
  rw [card_range] at h
  rw [Nat.card_Icc]
  omega

theorem crossed_edge {a b : ℕ} (p : 0 < b) (near : Close x a) (cell : x/b/2=y/b/2)
    (diff : a/b≠x/b) : x ∈ fringe y b := by
  have within : 2*(y/b/2) ≤ x/b ∧ x/b ≤ 2*(y/b/2)+1 := by omega
  obtain ⟨r,l,u,v,w⟩ : ∃ r, 2*(y/b/2) ≤ r ∧ r < 2*(y/b/2)+3 ∧ r*b ≤ x+2 ∧ x ≤ r*b+2 := by
    rcases near with ⟨c,d⟩
    rcases lt_or_gt_of_ne diff with h|h
    · exact ⟨x/b,by omega,by omega,by have := Nat.div_mul_le_self x b; omega,
        by have := Nat.lt_mul_of_div_lt h p; omega⟩
    refine ⟨x/b+1,by omega,by omega,((Nat.le_div_iff_mul_le p).mp h).trans d,?_⟩
    have := Nat.lt_mul_div_succ x p
    rw [mul_comm] at this
    omega
  apply mem_biUnion.mpr
  refine ⟨r-2*(y/b/2),mem_range.mpr (by omega),?_⟩
  rw [Nat.add_sub_of_le l,mem_Icc]
  omega

theorem disjoint_pair (h : x < 2^w) (i : y < 2^w) (e : x ≤ y)
    (a : x ∉ avoid w y) (b : y ∉ avoid w x) : x+10 ≤ y ∧ Secure x y := by
  rw [avoid,mem_union,mem_Icc,not_or] at a b
  refine ⟨by omega,?_⟩
  intro j eq
  have atj := (level_at eq).2
  have le := level_le h i
  have jmem : j ∈ range w := mem_range.mpr (by omega)
  constructor
  · intro l near
    by_contra v
    exact a.2 (mem_biUnion.mpr ⟨j,jmem,crossed_edge (by positivity) near atj v⟩)
  intro l near
  by_contra v
  exact b.2 (mem_biUnion.mpr ⟨j,jmem,crossed_edge (by positivity) near atj.symm v⟩)
#print axioms TwoErasures.Census.disjoint_pair
end Census
end TwoErasures
