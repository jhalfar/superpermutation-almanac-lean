import Sharp.Height

open CoefficientTwoPrecision CoefficientTwoPrecision.FiniteRoles
open PositiveParking Equiv.Perm

open Finset
namespace TwoErasures

variable {k M n m : ℕ} {A B : Place k}


open Deletion

variable {R s w : ℕ}

def stamp (w : ℕ) : {k : ℕ} → (Fin k → ℕ) → Summary k w
  | 0, _ => locator 0 w []
  | _+1, q => register w q

theorem match_stamp (hk : 0 < k) {q z : Fin k → ℕ} {F G : Place k} {p t : Vec k} {v : ℤ}
    (e : LineUp q z F G p t v M R) (bound : M ≤ 2^w) (reg : stamp w q=stamp w z) :
    ∀ i j, Matches F G i j → i=j := by
  cases k
  · omega
  exact e.same_index bound reg

theorem binary (x i : Fin k) : 0 ≤ progress x i ∧ progress x i ≤ 1 := by
  unfold progress
  split <;> decide

def Collision (M n m : ℕ) (q z : Fin k → ℕ) (A B : Place k) : Prop :=
  ∀ i j, Matches (atTime M n A) (atTime M m B) i j →
    (q i : ZMod M)+visits M n i=↑(z j)+visits M m j

theorem Collision.align (hk : 0 < k) {q z : Fin k → ℕ}
    (e : Collision M n m q z A B) (a : n < M*k) (b : m < M*k)
    (l : Shape M k R q) (r : Shape M k R z) :
    ∃ v, LineUp q z (atTime M n A) (atTime M m B) (progress (front hk n))
      (progress (front hk m)) v M R := by
  apply Meeting.unroll (d:= (↑(m/k : ℕ) : ZMod M) - (↑(n/k : ℕ) : ZMod M)) _ l r hk
  refine ⟨binary _,binary _,?_⟩
  intro i j h
  have g := e _ _ h
  rw [visits_val hk a,visits_val hk b] at g
  linear_combination g

theorem separate {C : Type} {q z : Fin (2*s) → ℕ} {A B : Place (2*s)}
    {paint : Vec (2*s) → C} (hk : 0 < 2*s) (div : 2*s+1 ∣ M)
    (det : Detected s (2*R) paint) (bound : M ≤ 2^w)
    (l : Shape M (2*s) R q) (r : Shape M (2*s) R z)
    (reg : stamp w q=stamp w z) (col : paint (gaps M q)=paint (gaps M z))
    (h : sign A=sign B) (a : n < M*(2*s)) (b : m < M*(2*s))
    (e : Collision M n m q z A B) : q=z ∧ A=B := by
  obtain ⟨v,u⟩ := e.align hk a b l r
  have diag := match_stamp hk u bound reg
  have ap := apart_front hk (dvd_mul_right _ _) h a b diag
  have eq := u.same_gap diag det col ap
  refine ⟨eq,identify hk div h a diag ?_⟩
  intro i t
  rw [eq] at e
  exact add_left_cancel (e _ _ t)
#print axioms TwoErasures.separate
end TwoErasures
