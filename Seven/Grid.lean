import Seven.ThroughRows
import Seven.AdaptiveRows

/- Every open parent can be discharged directly or by finishing its missing
   children. The list is computed from the hypotheses of two independent
   reductions, so closing the last child really removes the parent. -/
namespace SuperpermLowerBounds.Seven.Prefix.Grid

open Paid

def children (i : Nat) : List Nat :=
  (List.range 19).filter fun j => decide (i + 91 * j ∉ combIds ∧ i + 91 * j ∉ ridgeIds ∧ i + 91 * j ∉ claspIds)

def parents : List Nat :=
  (List.range 91).filter fun i =>
    decide (i ∉ bankIds ∧ i ∉ rakeIds ∧ i ∉ wholeIds ∧ i ∉ claspFullIds ∧ children i ≠ [])

def Remaining : Prop :=
  ∀ i ∈ parents, (raked1 i (i + 1) = false ∨ ridgeParent i (i + 1) = false ∨ claspParent i (i + 1) = false) ∨
    ∀ j ∈ children i, split1 (i + 91 * j) (i + 91 * j + 1) = false ∨
      ridge1 (i + 91 * j) (i + 91 * j + 1) = false ∨ clasp1 (i + 91 * j) (i + 91 * j + 1) = false

theorem discharge (rest : Remaining) : LeftT1 := by
  intro i hi hb hr hw hf
  have child (j : Nat) (hj : j < 19) (hs : i + 91 * j ∉ combIds)
      (hg : i + 91 * j ∉ ridgeIds) (hc : i + 91 * j ∉ claspIds) :
      j ∈ children i := by
    simp [children, hj, hs, hg, hc]
  by_cases full : children i = []
  · right
    intro j hj hs hg hc
    have mem := child j hj hs hg hc
    simp [full] at mem
  have p : i ∈ parents := by
    simp [parents, hi, hb, hr, hw, hf, full]
  rcases rest i p with done | fill
  · exact Or.inl done
  exact Or.inr fun j hj hs hg hc => fill j (child j hj hs hg hc)

/-- Specialize the K theorem to the remaining parents and children.
    The K arguments are inferred from the current proof of throughRows. -/
theorem finish (rest : Remaining) : AfterRows := throughRows (useT1 (discharge rest))

end SuperpermLowerBounds.Seven.Prefix.Grid
