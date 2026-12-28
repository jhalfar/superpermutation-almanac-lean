import HingeWalk
import HingeRows
namespace SuperpermLowerBounds.Seven.Ports.Hinge
open S (PermW DoorEq)
open Packed

variable {enc : List ℕ → ℕ} {ci nxt : ℕ → ℕ} {s3 s4 : ℕ → List ℕ} {jl : List ℕ} {st : ℕ}
    {fn : Call} {top occ : ℕ} {B : ByteArray} {used more : Words} {m n : ℕ}

theorem stride (E : PS.Enc 7 enc ci nxt s3 s4 jl st)
    {v : List ℕ} {R : Words} (perm : ∀ w ∈ v::R, PermW 7 w)
    (door : (v::R).IsChain (DoorEq 7)) :
    nxt^[R.length] (enc v) = enc ((v::R).getLast (List.cons_ne_nil _ _)) := by
  induction R generalizing v
  · rfl
  rename_i a t ih
  have z := List.isChain_cons_cons.mp door
  rw [List.getLast_cons (List.cons_ne_nil _ _),List.length_cons,Function.iterate_succ_apply,
    E.nxt_eq _ _ (perm _ List.mem_cons_self) z.1]
  exact ih (fun x hx => perm _ (List.mem_cons_of_mem _ hx)) z.2

def Wins (enc : List ℕ → ℕ) (ci : ℕ → ℕ) (fn : Call) (used : Words)
    (r : Row) (m : ℕ) : Prop :=
  ∀ t z Z, Visible enc ci Z t z used → (strip r fn t z m Z).size = 0

def Covers (enc : List ℕ → ℕ) (ci : ℕ → ℕ) (fn : Call) (used more : Words)
    (r : Row) (m : ℕ) : Prop :=
  Wins enc ci fn used r m ∧
  (Wins enc ci fn used r (m%32) ∨
    (Owns enc ci (used++more) r.keys ∧ ∀ t z Z, Visible enc ci Z t z (used++more) →
      (fn 0 r.ends.c5 t z Z).size = 0))

theorem grant (E : PS.Enc 7 enc ci nxt s3 s4 jl st) (ok : Orderly fn)
    {v : List ℕ} {R : Words}
    (len : R.length ≤ 5) (bit : m / 2^R.length % 2 = 1)
    (perm : ∀ w ∈ v::R, PermW 7 w) (door : (v::R).IsChain (DoorEq 7))
    (words : ∀ u ∈ used, PermW 7 u)
    (fresh : ∀ u ∈ used, ∀ w ∈ v::R, ¬ u ~r w) (pw : (v::R).Pairwise (fun a b => ¬ a ~r b))
    (fin : ∀ t z Z, Visible enc ci Z t z (used ++ v::R) →
      (fn (5-R.length) (enc ((v::R).getLast (List.cons_ne_nil _ _))) t z Z).size = 0) :
    Covers enc ci fn used (v::R) (row ci nxt (enc v)) m := by
  refine ⟨fun _ _ _ a => strip_found E ok len bit perm door a words fresh pw fin,?_⟩
  by_cases full : R.length = 5
  · right
    refine ⟨?_,?_⟩
    · intro c hc
      obtain ⟨w,hw,e⟩ := target_labels E (allSix:=true) perm door (fun _ => full) hc
      exact ⟨w,List.mem_append_right _ hw,e⟩
    have e := stride E perm door
    rw [full] at e
    have h : (row ci nxt (enc v)).ends.c5 = enc ((v::R).getLast (List.cons_ne_nil _ _)) := e
    rw [h]
    rw [full] at fin
    exact fin
  left
  have bit' : m%32 / 2^R.length % 2 = 1 := by
    have n : R.length = 0 ∨ R.length = 1 ∨ R.length = 2 ∨ R.length = 3 ∨ R.length = 4 := by omega
    rcases n with e|e|e|e|e <;> rw [e] at bit ⊢ <;> norm_num at bit ⊢ <;> omega
  exact fun _ _ _ a => strip_found E ok len bit' perm door a words fresh pw fin

def Agrees (p : Posts) (wide : Bool) (fn : Call) : Prop :=
  ∀ u v, wide = true → p u = p v → ∀ t z B, fn 0 u t z B = fn 0 v t z B

variable {wide : Bool} {p : Posts} {x y : Arc}

theorem grant_pair (ok : Orderly fn) (agree : Agrees p wide fn) (sameXY : same p x y = true)
    (h : Covers enc ci fn used more x.row m ∨ Covers enc ci fn used more y.row n)
    (viz : Visible enc ci B top occ used) :
    (visitPair wide x.row y.row fn top occ m n B).size = 0 := by
  simp only [same,Bool.and_eq_true,beq_iff_eq] at sameXY
  obtain ⟨⟨a,b⟩,post⟩ := sameXY
  unfold visitPair
  split
  · rename_i ready
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ready
    have active := ready.1.1.1.1.1
    have room := ready.1.1.1.1.2
    let Z := coupled x.row y.row fn top occ B
    have vizZ : Visible enc ci Z top occ used := viz.sub (coupled_returns ok)
    by_cases zero : (Z.size == 0) = true
    · simp only [Z] at zero
      rw [ite_eq_left zero]
      exact beq_iff_eq.mp zero
    rw [ite_eq_right zero]
    rcases h with ⟨_,short|⟨own,close⟩⟩|⟨_,short|⟨own,close⟩⟩
    · have z := short _ _ _ vizZ
      rw [ite_eq_left (beq_iff_eq.mpr z)]
      exact z
    · have current := viz.together room more 0 (by decide) a b (fun _ => own) (by simp)
      have z := close _ occ _ current
      exfalso
      apply zero
      simp only [Z,coupled,z,beq_self_eq_true,ite_true]
    · dsimp only
      split
      · exact beq_iff_eq.mp (by assumption)
      exact short _ _ _ (vizZ.sub (strip_returns ok))
    have current := viz.together room more 1 (by decide) a b (by simp) (fun _ => own)
    have z := close _ occ _ current
    exfalso
    apply zero
    simp only [Z,coupled,agree _ _ active post,z,beq_self_eq_true,ite_true]
  rcases h with hx|hy
  · have z := hx.1 _ _ _ viz
    rw [ite_eq_left (beq_iff_eq.mpr z)]
    exact z
  dsimp only
  split
  · exact beq_iff_eq.mp (by assumption)
  exact hy.1 _ _ _ (viz.sub (strip_returns ok))
end SuperpermLowerBounds.Seven.Ports.Hinge
