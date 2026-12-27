import Lean
import Auto.Core

/-! What the files with the states and the evaluated lemmas need: the two forms of a state, and `krfl`. -/

namespace SuperpermLowerBounds.Auto

/-- The state with the table `T` and the six following states. -/
macro "S!" T:ident c0:ident c1:ident c2:ident c3:ident c4:ident c5:ident : term =>
  `(fun q B => @W.rec L6 (fun x => Bool) (fun g => g $c0 $c1 $c2 $c3 $c4 $c5 B) ($T q))
/-- The state that asks two tables (light, heavy). -/
macro "S2!" T:ident c0:ident c1:ident c2:ident c3:ident c4:ident c5:ident
    U:ident e0:ident e1:ident e2:ident e3:ident e4:ident e5:ident : term =>
  `(fun q B => @Bool.rec (fun _ => Bool) false (@W.rec L6 (fun x => Bool) (fun g => g $e0 $e1 $e2 $e3 $e4 $e5 B) ($U q))
    (@W.rec L6 (fun x => Bool) (fun g => g $c0 $c1 $c2 $c3 $c4 $c5 B) ($T q)))

/-- `Yes! a q B`: the state `a` answers `true` at the word `q` with the marks `B`, that is `a q B = true`: no sequence is found
from there. The numerals are raw literals: the kernel is slow on the `OfNat` form of a number this large. -/
macro "Yes!" a:ident q:num B:num : term => `($a (nat_lit $q) (nat_lit $B) = Bool.true)

open Lean Elab Tactic in
/-- `krfl` closes `a = b` by `Eq.refl` and leaves the comparison to the kernel. -/
elab "krfl" : tactic => do
  let g ← getMainGoal
  match (← instantiateMVars (← g.getType)).consumeMData.eq? with
  | some (ty, a, _) => g.assign (mkApp2 (mkConst ``Eq.refl [1]) ty a); setGoals (← getGoals).tail
  | none => throwError "krfl: no equation"

end SuperpermLowerBounds.Auto
