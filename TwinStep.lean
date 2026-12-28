import TwinRun
import PivotBulk

/- The first traversal has the same stack invariant as BulkStep. At
   its gate, the return value is supplied by the existing Bulk loop. -/

namespace SuperpermLowerBounds.Seven.Ports.Twin
open Diagram
open Flash (assemble choose)
open Hinge (Orderly Returns Group sweep_returns Agrees Call fullEnds)

open Braid (Pack paid paid_returns mode actions starts order)

variable {ci nxt key : ℕ → ℕ} {s3 s4 : ℕ → List ℕ}
    {fn : Call} {top occ : ℕ} {B : ByteArray} {m prev e : ℕ}
    {js wide : Bool} {arcs : Pack}

theorem loop_returns (light : ℕ → ℕ → ℕ → List Group) (heavy : ℕ → ℕ → Pack) (code : Array Line)
    (js : Bool) (fg nt : ℕ) (g : Gate) (f i q p t z : ℕ) (X : ByteArray) :
    Returns (loop light heavy code js fg nt g f i q p t z X) X := by
  induction f generalizing i q p t z X
  · exact .zero rfl
  rename_i f ih
  have clean : ∀ a : Action, Orderly
      (fun h e top occ B => loop light heavy code js fg nt g f a.dest[h]! e h top occ B) :=
    fun a h e top occ B => ih _ _ _ _ _ _
  rw [loop]
  try dsimp only
  split
  · exact .zero rfl
  split
  · try dsimp only
    have first : Returns (if (screen p code[i]!.left).mask != 0 then
        Hinge.sweep js (f != fg + 1) p 0 (screen p code[i]!.left).mask t z
          (fun h e top occ B => loop light heavy code js fg nt g f code[i]!.left.dest[h]! e h top occ B)
          (light q p (screen p code[i]!.left).mask) X else X) X := by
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
  split
  · exact Bulk.loop_returns _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact .refl _

abbrev primary (ci nxt key : ℕ → ℕ) (s3 s4 : ℕ → List ℕ) :=
  loop (fun q => Flash.choose (assemble ci nxt s3 (starts key nxt s4 0) q))
    (fun q prev => actions ci nxt key s3 s4 q (mode prev))

def go (ci nxt key : ℕ → ℕ) (s3 s4 : ℕ → List ℕ) (code : Array Line)
    (js : Bool) (fg nt : ℕ) (g : Gate) (f : ℕ) (a : Action) : Call :=
  fun h d t z Y => primary ci nxt key s3 s4 code js fg nt g f a.dest[h]! d h t z Y

def batch (ci nxt key : ℕ → ℕ) (s3 s4 : ℕ → List ℕ) (code : Array Line)
    (js : Bool) (fg nt : ℕ) (g : Gate) (f q prev e top occ : ℕ) (a : Action) (B : ByteArray) :=
  if a.mask != 0 then
    let fn := go ci nxt key s3 s4 code js fg nt g f a
    if e = 0 then
      Hinge.sweep js (f != fg+1) prev 0 a.mask top occ fn
        (Flash.choose (assemble ci nxt s3 (starts key nxt s4 0) q) prev a.mask) B
    else paid js (f != fg+1) prev a.mask top occ fn
      (actions ci nxt key s3 s4 q (mode prev)) B
  else B

variable {fg nt f i q : ℕ} {g : Gate} {a : Action} {code : Array Line}

theorem run_primary :
    primary ci nxt key s3 s4 code js fg nt g (f+1) i q prev top occ B =
      if code[i]!.bad then ByteArray.empty
      else if f != fg then
        let Y := batch ci nxt key s3 s4 code js fg nt g f q prev 0 top occ (screen prev code[i]!.left) B
        if Y.size = 0 then Y
        else batch ci nxt key s3 s4 code js fg nt g f q prev 1 top occ code[i]!.right Y
      else if (q+8192*code[i]!.d)%nt == g.target then
        Bulk.primary ci nxt key s3 s4 code js g.later g.parts ⟨g.part,g.part+1⟩
          (f+1) i q prev top occ B
      else B := by
  unfold primary
  rw [loop]
  simp only [batch,beq_iff_eq,ite_true,one_ne_zero,ite_false]
  rfl

theorem compatible :
    Agrees (fullEnds ci nxt s3 (starts key nxt s4 0)) (f != fg+1)
      (go ci nxt key s3 s4 code js fg nt g f a) := by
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
      have light (m : ℕ) : Flash.choose (assemble ci nxt s3 (starts key nxt s4 0) u) 0 m =
          Flash.choose (assemble ci nxt s3 (starts key nxt s4 0) v) 0 m := by
        simp only [Flash.choose,assemble,beq_self_eq_true,ite_true,pair]
      rw [run_primary,run_primary]
      have hne : (f != fg) = true := bne_iff_ne.mpr diff
      simp only [hne,ite_true,batch,light,pay,one_ne_zero,ite_false]

theorem orderly : Orderly (go ci nxt key s3 s4 code js fg nt g f a) :=
  fun _ _ _ _ _ => loop_returns _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem batch_returns :
    Returns (batch ci nxt key s3 s4 code js fg nt g f q prev e top occ a B) B := by
  unfold batch
  split
  · split
    · exact sweep_returns orderly
    exact paid_returns orderly
  exact .refl _

/-- Once a gate is behind the current state, every gate index works. -/
theorem past_gate {enc : List ℕ → ℕ} {tp later parts j : ℕ} {last : List ℕ}
    {rest : List PS.TRow} (tr : Planned enc code fg nt tp f i prev last rest)
    (past : f ≤ later) : Planned enc code later parts j f i prev last rest := by
  induction tr with
  | hit inside now => exact .hit inside now
  | @move f i p q k v R ts inside _ tag length allow later' ih =>
    exact .move inside (by omega) tag length allow (ih (by omega))

/-- A fixed path crosses the second gate at most once. Choose its
    residue at that crossing, or zero if it never reaches the gate. -/
theorem second_gate {enc : List ℕ → ℕ} {tp later parts : ℕ} {last : List ℕ}
    {rest : List PS.TRow} (hm : 0 < parts) (tr : Planned enc code fg nt tp f i prev last rest) :
    ∃ j, j < parts ∧ Planned enc code later parts j f i prev last rest := by
  induction tr with
  | hit inside now => exact ⟨0, hm, .hit inside now⟩
  | @move f i p q k v R ts inside _ tag length allow tr' ih =>
    by_cases test : f-1 = later
    · exact ⟨(enc q + 8192*code[i]!.d) % parts, Nat.mod_lt _ hm,
        .move inside (.inr (.inr rfl)) tag length allow (past_gate tr' test.le)⟩
    obtain ⟨j,hj,h⟩ := ih
    exact ⟨j,hj,.move inside (.inr (.inl test)) tag length allow h⟩

end SuperpermLowerBounds.Seven.Ports.Twin
