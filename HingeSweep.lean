import HingeGrant
import Planned

namespace SuperpermLowerBounds.Seven.Ports.Hinge
open Diagram
open Packed

def single (js wide : Bool) (prev e m top occ : ℕ) (fn : Call) (g : Group)
    (B : ByteArray) : ByteArray :=
  match g with
  | .one x => strip x.row fn top occ (mask x js prev e m) B
  | .two x y => visitPair wide x.row y.row fn top occ (mask x js prev e m) (mask y js prev e m) B

variable {enc : List ℕ → ℕ} {ci nxt : ℕ → ℕ} {s3 s4 : ℕ → List ℕ} {jl : List ℕ} {st : ℕ}
    {fn : Call} {top occ : ℕ} {B : ByteArray} {used more : Words} {m prev e : ℕ}
    {js wide : Bool} {p : Posts}

theorem sweep_cons (g : Group) (gs : List Group) :
    Hinge.sweep js wide prev e m top occ fn (g::gs) B =
      let Z := single js wide prev e m top occ fn g B
      if Z.size = 0 then Z else Hinge.sweep js wide prev e m top occ fn gs Z := by
  rw [Hinge.sweep.eq_def]
  simp only [single,beq_iff_eq]
  cases g <;> rfl

theorem single_returns (g : Group) (ok : Orderly fn) :
    Returns (single js wide prev e m top occ fn g B) B := by
  cases g
  · exact strip_returns ok
  exact pair_returns ok

theorem single_found {g : Group} {a : Arc} (ok : Orderly fn) (agree : Agrees p wide fn)
    (owns : Holds p a g) (hits : Covers enc ci fn used more a.row (mask a js prev e m))
    (viz : Visible enc ci B top occ used) :
    (single js wide prev e m top occ fn g B).size = 0 := by
  cases g with
  | one x =>
      change a = x at owns
      subst a
      exact hits.1 _ _ _ viz
  | two x y =>
      obtain ⟨paired,side⟩ := owns
      refine grant_pair (more:=more) ok agree paired ?_ viz
      rcases side with rfl|rfl
      · exact .inl hits
      exact .inr hits

theorem sweep_found {gs : List Group} {g : Group} {a : Arc}
    (ok : Orderly fn) (agree : Agrees p wide fn) (mem : g ∈ gs)
    (owns : Holds p a g) (hits : Covers enc ci fn used more a.row (mask a js prev e m))
    (viz : Visible enc ci B top occ used) :
    (Hinge.sweep js wide prev e m top occ fn gs B).size = 0 := by
  induction gs generalizing B
  · cases mem
  rename_i h gs ih
  rw [sweep_cons]
  dsimp only
  rcases List.mem_cons.mp mem with rfl|t
  · have f := single_found ok agree owns hits viz
    rw [ite_eq_left f]
    exact f
  split
  · assumption
  exact ih t (viz.sub (single_returns h ok))

abbrev main (ci nxt : ℕ → ℕ) (s3 s4 : ℕ → List ℕ) :=
  Hinge.loop (ready ci nxt s3 s4 0) (ready ci nxt s3 s4 1)

def go (ci nxt : ℕ → ℕ) (s3 s4 : ℕ → List ℕ) (code : Array Line)
    (js : Bool) (fg nt tp f : ℕ) (a : Action) : Call :=
  fun h d t z Y => main ci nxt s3 s4 code js fg nt tp f a.dest[h]! d h t z Y

def batch (ci nxt : ℕ → ℕ) (s3 s4 : ℕ → List ℕ) (code : Array Line)
    (js : Bool) (fg nt tp f q prev e top occ : ℕ) (a : Action) (B : ByteArray) :=
  if a.mask != 0 then Hinge.sweep js (f != fg+1) prev e a.mask top occ
    (go ci nxt s3 s4 code js fg nt tp f a) (ready ci nxt s3 s4 e q prev) B else B

variable {fg nt tp f i q : ℕ} {a : Action} {code : Array Line}

theorem run_main :
    main ci nxt s3 s4 code js fg nt tp (f+1) i q prev top occ B =
      if code[i]!.bad then ByteArray.empty
      else if f != fg || (q+8192*code[i]!.d)%nt == tp then
        let Y := batch ci nxt s3 s4 code js fg nt tp f q prev 0 top occ (screen prev code[i]!.left) B
        if Y.size = 0 then Y
        else batch ci nxt s3 s4 code js fg nt tp f q prev 1 top occ code[i]!.right Y
      else B := by
  unfold main
  rw [Hinge.loop]
  simp only [batch,beq_iff_eq]
  rfl

theorem compatible :
    Agrees (fullEnds ci nxt s3 s4) (f != fg+1) (go ci nxt s3 s4 code js fg nt tp f a) := by
  intro u v wide pair t z Y
  unfold go
  cases f with
  | zero => rfl
  | succ f =>
      have diff : f ≠ fg := by
        intro e
        simp [e] at wide
      rw [run_main,run_main]
      have hne : (f != fg) = true := bne_iff_ne.mpr diff
      simp only [hne,Bool.true_or,ite_true,batch,ready,
        beq_self_eq_true,pair]

theorem orderly : Orderly (go ci nxt s3 s4 code js fg nt tp f a) :=
  fun _ _ _ _ _ => loop_returns _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem batch_returns :
    Returns (batch ci nxt s3 s4 code js fg nt tp f q prev e top occ a B) B := by
  unfold batch
  split
  · exact sweep_returns orderly
  exact .refl _

end SuperpermLowerBounds.Seven.Ports.Hinge
