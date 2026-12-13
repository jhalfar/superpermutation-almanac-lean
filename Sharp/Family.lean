import Sharp.Separate

open CoefficientTwoPrecision CoefficientTwoPrecision.FiniteRoles
open PositiveParking Equiv.Perm

open Finset
namespace TwoErasures

variable {k M n m R s w : ℕ} {A B : Place k}


variable {q z : Fin k → ℕ}

def Shape.slots (a : Shape M k R q) (i : Fin k) : Fin M := ⟨q i,a.lt i⟩

theorem real_collision {α : Type} [DecidableEq α] (hM : 0 < M) (l : Shape M k R q)
    (r : Shape M k R z) (test : α → Bool) (bg : Fin M → α) (emb : Role k → α)
    (bi : Function.Injective bg) (ei : Function.Injective emb)
    (bt : ∀ i, test (bg i)=true) (et : ∀ c, test (emb c)=false)
    (a b : ℕ)
    (e : (ActualPrefix.prefixBase hM bg emb A (repeatWord M (List.finRange k))
      (fun i => l.slots i.rev) n a).IsRotated
      (ActualPrefix.prefixBase hM bg emb B (repeatWord M (List.finRange k))
        (fun i => r.slots i.rev) m b)) : Collision M n m q z A B := by
  intro i j h
  have t := ActualMatching.matched_cuts_eq test bg emb bi ei bt et _ _ _ _ _ _ e i.rev j.rev h
  have v := congrArg (fun x : Fin M => (x.val : ZMod M)) t
  simp only [LiteralSchedule.executeCuts_count,Fin.rev_rev,Shape.slots,ZMod.natCast_mod,Nat.cast_add] at v
  exact v

abbrev Seed (k : ℕ) := (Fin k → ℕ) × Place k

structure Family (M k R : ℕ) (T : Finset (Seed k)) : Prop where
  valid : ∀ x ∈ T, Shape M k R x.1
  unique : ∀ x ∈ T, ∀ y ∈ T, ∀ n < M*k, ∀ m < M*k,
    Collision M n m x.1 y.1 x.2 y.2 → x=y

theorem family {C : Type} (paint : Vec (2*s) → C) (hk : 0 < 2*s)
    (div : 2*s+1 ∣ M) (det : Detected s (2*R) paint) (bound : M ≤ 2^w)
    (T : Finset (Fin (2*s) → ℕ)) (valid : ∀ x ∈ T, Shape M (2*s) R x)
    (same : ∀ x ∈ T, ∀ y ∈ T, stamp w x=stamp w y ∧ paint (gaps M x)=paint (gaps M y)) :
    ∃ U : Finset (Seed (2*s)), Family M (2*s) R U ∧ T.card*(2*s+1).factorial ≤ 2*U.card := by
  obtain ⟨E,e,sg⟩ := pool (2*s)
  refine ⟨T ×ˢ E,⟨fun x l => valid _ (mem_product.mp l).1,?_⟩,?_⟩
  · intro x l y r n u m v g
    obtain ⟨a,b⟩ := mem_product.mp l
    obtain ⟨c,d⟩ := mem_product.mp r
    obtain ⟨reg,col⟩ := same _ a _ c
    obtain ⟨i,j⟩ := separate hk div det bound (valid _ a) (valid _ c) reg col (sg _ b _ d) u v g
    exact Prod.ext i j
  rw [card_product]
  exact (Nat.mul_le_mul_left T.card e).trans_eq (by ring)
#print axioms TwoErasures.real_collision
#print axioms TwoErasures.family
end TwoErasures
