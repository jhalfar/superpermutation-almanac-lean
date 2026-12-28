import HingePaint
namespace SuperpermLowerBounds.Seven.Ports.Hinge
open Diagram Packed

def Orderly (fn : Call) : Prop :=
  ∀ h e top occ B, Returns (fn h e top occ B) B

theorem Returns.zero {A B : ByteArray} (z : A.size = 0) : Returns A B := by
  intro i hi
  exact (hi (S.get!_of_size_zero A z i)).elim

variable {fn : Call} {tail : ℕ → ℕ → ByteArray → ByteArray} {h c d m n top occ : ℕ}
    {B : ByteArray}

theorem point_returns (ok : Orderly fn) (back : ∀ m o X, Returns (tail m o X) X) :
    Returns (point fn top tail h c d m occ B) B := by
  unfold point
  split
  · exact .refl _
  try dsimp only
  split
  · exact .refl _
  try dsimp only
  let Z := if m % 2 == 1 then fn h d top (activate occ (B.get! c)) (B.set! c 1) else B.set! c 1
  have res : Returns Z (B.set! c 1) := by
    unfold Z
    split
    · exact ok _ _ _ _ _
    exact .refl _
  by_cases z : (Z.size == 0) = true
  · rw [ite_eq_left z]
    exact .zero (beq_iff_eq.mp z)
  rw [ite_eq_right z]
  exact ((back _ _ _).trans res).back

theorem strip_returns {r : Row} (ok : Orderly fn) :
    Returns (strip r fn top occ m B) B := by
  unfold strip
  split
  · try dsimp only
    exact point_returns ok fun _ _ _ => point_returns ok fun _ _ _ =>
      point_returns ok fun _ _ _ => point_returns ok fun _ _ _ =>
      point_returns ok fun _ _ _ => point_returns ok fun _ _ _ => .refl _
  exact .refl _

theorem coupled_returns {x y : Row} (ok : Orderly fn) :
    Returns (coupled x y fn top occ B) B := by
  unfold coupled
  try dsimp only
  split
  · exact .zero (beq_iff_eq.mp (by assumption))
  exact (ok _ _ _ _ _).unpaint.unpaint

theorem pair_returns {x y : Row} {wide : Bool} (ok : Orderly fn) :
    Returns (visitPair wide x y fn top occ m n B) B := by
  unfold visitPair
  split
  · try dsimp only
    split
    · exact coupled_returns ok
    try dsimp only
    split
    · exact (strip_returns ok).trans (coupled_returns ok)
    exact (strip_returns ok).trans ((strip_returns ok).trans (coupled_returns ok))
  try dsimp only
  split
  · exact strip_returns ok
  exact (strip_returns ok).trans (strip_returns ok)

theorem sweep_returns {js wide : Bool} {prev e : ℕ} {xs : List Group}
    (ok : Orderly fn) : Returns (sweep js wide prev e m top occ fn xs B) B := by
  induction xs generalizing B
  · exact .refl _
  rename_i g xs ih
  rw [Hinge.sweep.eq_def]
  cases g <;> try dsimp only
  · split
    · exact strip_returns ok
    exact ih.trans (strip_returns ok)
  split
  · exact pair_returns ok
  exact ih.trans (pair_returns ok)

theorem loop_returns (light heavy : ℕ → ℕ → List Group) (code : Array Line)
    (js : Bool) (fg nt tp f i q p t z : ℕ) (X : ByteArray) :
    Returns (loop light heavy code js fg nt tp f i q p t z X) X := by
  induction f generalizing i q p t z X
  · exact .zero rfl
  rename_i f ih
  have clean : ∀ a : Action, Orderly
      (fun h e top occ B => loop light heavy code js fg nt tp f a.dest[h]! e h top occ B) :=
    fun a h e top occ B => ih _ _ _ _ _ _
  rw [loop]
  try dsimp only
  split
  · exact .zero rfl
  split
  · try dsimp only
    have first : Returns (if (screen p code[i]!.left).mask != 0 then
        sweep js (f != fg + 1) p 0 (screen p code[i]!.left).mask t z
          (fun h e top occ B => loop light heavy code js fg nt tp f code[i]!.left.dest[h]! e h top occ B)
          (light q p) X else X) X := by
      split
      · exact sweep_returns (clean code[i]!.left)
      exact .refl _
    by_cases has : ((screen p code[i]!.left).mask != 0) = true
    · rw [ite_eq_left has] at first ⊢
      split
      · exact first
      split
      · exact (sweep_returns (clean code[i]!.right)).trans first
      exact first
    rw [ite_eq_right has] at first ⊢
    split
    · exact first
    split
    · exact (sweep_returns (clean code[i]!.right)).trans first
    exact first
  exact .refl _

end SuperpermLowerBounds.Seven.Ports.Hinge
