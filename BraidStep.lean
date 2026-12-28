import Fast7.Braid
import HingeSweep

namespace SuperpermLowerBounds.Seven.Ports.Braid
open Diagram
open Hinge (Orderly Returns Group sweep_returns Agrees Call fullEnds)

variable {ci nxt key : ℕ → ℕ} {s3 s4 : ℕ → List ℕ}
    {fn : Call} {top occ : ℕ} {B : ByteArray} {m prev e : ℕ}
    {js wide : Bool} {arcs : Pack}

theorem paid_returns (ok : Orderly fn) :
    Returns (paid js wide prev m top occ fn arcs B) B := by
  unfold paid
  try dsimp only
  split
  · exact sweep_returns ok
  split
  · exact (sweep_returns ok).trans (sweep_returns ok)
  exact sweep_returns ok

theorem loop_returns (light : ℕ → ℕ → List Group) (heavy : ℕ → ℕ → Pack) (code : Array Line)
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
        Hinge.sweep js (f != fg + 1) p 0 (screen p code[i]!.left).mask t z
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
      · exact (paid_returns (clean code[i]!.right)).trans first
      exact first
    rw [ite_eq_right has] at first ⊢
    split
    · exact first
    split
    · exact (paid_returns (clean code[i]!.right)).trans first
    exact first
  exact .refl _

abbrev primary (ci nxt key : ℕ → ℕ) (s3 s4 : ℕ → List ℕ) :=
  loop (Hinge.ready ci nxt s3 (starts key nxt s4 0) 0)
    (fun q prev => actions ci nxt key s3 s4 q (mode prev))

def go (ci nxt key : ℕ → ℕ) (s3 s4 : ℕ → List ℕ) (code : Array Line)
    (js : Bool) (fg nt tp f : ℕ) (a : Action) : Call :=
  fun h d t z Y => primary ci nxt key s3 s4 code js fg nt tp f a.dest[h]! d h t z Y

def batch (ci nxt key : ℕ → ℕ) (s3 s4 : ℕ → List ℕ) (code : Array Line)
    (js : Bool) (fg nt tp f q prev e top occ : ℕ) (a : Action) (B : ByteArray) :=
  if a.mask != 0 then
    let fn := go ci nxt key s3 s4 code js fg nt tp f a
    if e = 0 then
      Hinge.sweep js (f != fg+1) prev 0 a.mask top occ fn
        (Hinge.ready ci nxt s3 (starts key nxt s4 0) 0 q prev) B
    else paid js (f != fg+1) prev a.mask top occ fn
      (actions ci nxt key s3 s4 q (mode prev)) B
  else B

variable {fg nt tp f i q : ℕ} {a : Action} {code : Array Line}

theorem run_primary :
    primary ci nxt key s3 s4 code js fg nt tp (f+1) i q prev top occ B =
      if code[i]!.bad then ByteArray.empty
      else if f != fg || (q+8192*code[i]!.d)%nt == tp then
        let Y := batch ci nxt key s3 s4 code js fg nt tp f q prev 0 top occ (screen prev code[i]!.left) B
        if Y.size = 0 then Y
        else batch ci nxt key s3 s4 code js fg nt tp f q prev 1 top occ code[i]!.right Y
      else B := by
  unfold primary
  rw [loop]
  simp only [batch,beq_iff_eq,ite_true,one_ne_zero,ite_false]
  rfl

theorem compatible :
    Agrees (fullEnds ci nxt s3 (starts key nxt s4 0)) (f != fg+1)
      (go ci nxt key s3 s4 code js fg nt tp f a) := by
  intro u v wide pair t z Y
  unfold go
  cases f with
  | zero => rfl
  | succ f =>
      have diff : f ≠ fg := by
        intro e
        simp [e] at wide
      have pay : actions ci nxt key s3 s4 u (mode 0) = actions ci nxt key s3 s4 v (mode 0) :=
        congrArg (order ci nxt (fullEnds ci nxt s3 (starts key nxt s4 0))) (congrArg Prod.snd pair)
      have light : Hinge.ready ci nxt s3 (starts key nxt s4 0) 0 u 0 =
          Hinge.ready ci nxt s3 (starts key nxt s4 0) 0 v 0 := by
        simp only [Hinge.ready,beq_self_eq_true,ite_true,pair]
      rw [run_primary,run_primary]
      have hne : (f != fg) = true := bne_iff_ne.mpr diff
      simp only [hne,Bool.true_or,ite_true,batch,light,pay,one_ne_zero,ite_false]

theorem orderly : Orderly (go ci nxt key s3 s4 code js fg nt tp f a) :=
  fun _ _ _ _ _ => loop_returns _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem batch_returns :
    Returns (batch ci nxt key s3 s4 code js fg nt tp f q prev e top occ a B) B := by
  unfold batch
  split
  · split
    · exact sweep_returns orderly
    exact paid_returns orderly
  exact .refl _

end SuperpermLowerBounds.Seven.Ports.Braid
