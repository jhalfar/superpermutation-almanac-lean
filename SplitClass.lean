import PivotBulk

/- Refine a single production residue while keeping every other interval intact.
   A trace can encounter the last-fuel gate at most once. Fuel zero is exempt. -/
namespace SuperpermLowerBounds.Seven.Ports
open Diagram

namespace Planned
variable {enc : List ℕ → ℕ} {code : Array Line} {fg n a f i p : ℕ}
    {q : List ℕ} {ts : List PS.TRow}

/-- No residue is consulted strictly below the split. -/
theorem below_gate (h : Planned enc code fg n a f i p q ts)
    (low : f ≤ fg) (n' a' : ℕ) : Planned enc code fg n' a' f i p q ts := by
  induction h with
  | hit inside now => exact .hit inside now
  | @move f i p q k v R ts inside _ tag length allow later ih =>
      refine .move inside ?_ tag length allow (ih (by omega))
      by_cases zero : f = 0
      · exact Or.inl zero
      exact Or.inr (Or.inl (by omega))

theorem refine_residue {m : ℕ} (h : Planned enc code fg n a f i p q ts)
    (hn : 0 < n) (hm : 0 < m) :
    ∃ j < m, Planned enc code fg (n*m) (a+n*j) f i p q ts := by
  induction h with
  | hit inside now => exact ⟨0, hm, .hit inside now⟩
  | @move f i p q k v R ts inside gate tag length allow later ih =>
      by_cases live : f ≠ 0 ∧ f-1 = fg
      · have val : (enc q + 8192*code[i]!.d) % n = a :=
          (gate.resolve_left live.1).resolve_left (not_not.mpr live.2)
        let z := (enc q + 8192*code[i]!.d) % (n*m)
        have eq : z % n = a :=
          (Nat.mod_mod_of_dvd _ (dvd_mul_right n m)).trans val
        have lt : z / n < m := by
          rw [Nat.div_lt_iff_lt_mul hn, Nat.mul_comm m n]
          exact Nat.mod_lt _ (Nat.mul_pos hn hm)
        refine ⟨z/n, lt, .move inside ?_ tag length allow
          (below_gate later (by omega) _ _)⟩
        exact Or.inr (Or.inr (by
          change z = a + n * (z / n)
          rw [← eq, Nat.mod_add_div]))
      obtain ⟨j,hj,h⟩ := ih
      refine ⟨j,hj,.move inside ?_ tag length allow h⟩
      by_cases zero : f = 0
      · exact Or.inl zero
      exact Or.inr (Or.inl (fun eq => live ⟨zero,eq⟩))
end Planned

namespace Bulk
theorem calm_refine {enc : List ℕ → ℕ} {code : Array Line} {js : Bool}
    {fuel fg n a m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (h : ∀ j < m, Braid.Calm enc code js fuel fg (n*m) (a+n*j)) :
    Braid.Calm enc code js fuel fg n a := by
  intro R rest first last hr hp hc hd ht hj hl ho tr
  obtain ⟨j,lt,later⟩ := tr.refine_residue hn hm
  exact h j lt R rest hr hp hc hd ht hj hl ho later

/-- All smaller native tasks use the same validated diagram. -/
theorem peak_refine {C : Scale} {caps : List (List ℕ)} {s lo hi ds q cap fuel n a m : ℕ}
    (hn : 0 < n) (hm : 0 < m)
    (h : ∀ j < m, peak C caps s lo hi true q cap fuel ds (n*m) (a+n*j) (a+n*j+1) = false) :
    Piece C caps s lo hi fuel ds n a (a+1) := by
  intro tp l r
  have ta : tp = a := by omega
  subst tp
  simp only [peak,plan_eq] at h
  have h0 := h 0 hm
  split at h0
  · rename_i good
    refine ⟨_,good,.inl (calm_refine hn hm ?_)⟩
    intro j lt
    have chk := h j lt
    rw [if_pos good] at chk
    exact launch_silent rfl chk (Nat.le_refl _) (by omega)
  contradiction

end Bulk
end SuperpermLowerBounds.Seven.Ports
