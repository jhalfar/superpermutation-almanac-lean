import Sharp.Rank

open Finset

namespace TwoErasures

open CoefficientTwoPrecision.FiniteRoles Deletion

variable {M m R w : ℕ} {β : Type}

def ordinary (q : Fin (m+1) → ℕ) := List.ofFn (fun i : Fin m => q i.succ)

variable {q z : Fin (m+1) → ℕ} {F G : Role (m+1) ≃ β} {p t : Vec (m+1)} {v : ℤ}

@[simp] theorem ordinary_length (q : Fin (m+1) → ℕ) : (ordinary q).length=m := by
  simp [ordinary]

theorem Shape.clean (h : Shape M (m+1) R q) : Clean (ordinary q) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  simp only [ordinary,List.getElem_ofFn]
  exact ⟨h.mono (Fin.succ_lt_succ_iff.mpr lt),h.safe _ _ (by simp) (Fin.succ_lt_succ_iff.mpr lt)⟩

theorem Shape.limited (h : Shape M (m+1) R q) (b : M≤2^w) :
    Limited (2^w) (ordinary q) := by
  intro i hi
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
  exact (h.lt _).trans_le b

theorem erase_fn {α : Type} (f : Fin (m+1) → α) (a : Fin (m+1)) :
    (List.ofFn f).eraseIdx a.val=List.ofFn (fun j => f (a.succAbove j)) := by
  have pos : a.val<(List.ofFn f).length := by rw [List.length_ofFn]; exact a.isLt
  apply List.ext_getElem
  · rw [List.length_eraseIdx_of_lt pos,List.length_ofFn,List.length_ofFn,Nat.add_sub_cancel]
  intro j hj gj
  rw [List.getElem_ofFn]
  by_cases lt : j < a.val
  · rw [List.getElem_eraseIdx_of_lt hj lt,List.getElem_ofFn,
        Fin.succAbove_of_castSucc_lt a _ (show (⟨j,_⟩:Fin m).castSucc < a from lt)]
    rfl
  · rw [List.getElem_eraseIdx_of_ge hj (by omega),List.getElem_ofFn,
        Fin.succAbove_of_le_castSucc a _ (show a≤(⟨j,_⟩:Fin m).castSucc from by exact le_of_not_gt lt)]
    rfl

theorem aligned_close {q z : Fin ((m+1)+1) → ℕ} {F G : Role ((m+1)+1) ≃ β}
    {p t : Vec ((m+1)+1)} {a b : Fin (m+1)}
    (e : LineUp q z F G p t v M R) (near : |v|≤1)
    (ha : F (some a.succ)=G none) (hb : G (some b.succ)=F none) :
    List.Forall₂ Close ((ordinary q).eraseIdx a.val) ((ordinary z).eraseIdx b.val) := by
  rw [ordinary,ordinary,erase_fn,erase_fn,List.forall₂_iff_get]
  refine ⟨by simp,?_⟩
  intro i hi gj
  simp only [List.get_eq_getElem,List.getElem_ofFn]
  have ge := e.above ha hb (Fin.succ ⟨i,by simpa using hi⟩)
  rw [Fin.succ_succAbove_succ,Fin.succ_succAbove_succ] at ge
  exact e.close near ge

def register (w : ℕ) (q : Fin (m+1) → ℕ) : Summary (m+1) w :=
  locator (m+1) w (ordinary q)

theorem hole_eq {q z : Fin ((m+1)+1) → ℕ} {F G : Role ((m+1)+1) ≃ β}
    {p t : Vec ((m+1)+1)} {a b : Fin (m+1)}
    (e : LineUp q z F G p t v M R) (near : |v|≤1)
    (bound : M≤2^w) (reg : register w q=register w z)
    (ha : F (some a.succ)=G none) (hb : G (some b.succ)=F none) : a=b := by
  apply Fin.ext
  apply locate e.a.clean e.b.clean (e.a.limited bound) (e.b.limited bound) _ _ _ _ reg
    (aligned_close e near ha hb)
  all_goals rw [ordinary_length]
  all_goals first | rw [ordinary_length] | omega

theorem LineUp.same_index (e : LineUp q z F G p t v M R)
    (bound : M≤2^w) (reg : register w q=register w z)
    (i j) (u : Matches F G i j) : i=j := by
  by_cases d : F none=G none
  · exact e.same_mobile d _ _ u
  obtain ⟨x,hx⟩ := crossed d
  obtain ⟨y,hy⟩ := crossed (Ne.symm d)
  suffices eq : x=y by subst y; exact e.same_hole hx hy _ _ u
  rcases e.mark_ok hx hy with ⟨l,r⟩|⟨l,r,s⟩
  · exact Fin.ext (l.trans r.symm)
  obtain ⟨a,rfl⟩ := Fin.exists_succ_eq.mpr (show x≠0 by intro h; simp [h] at l)
  obtain ⟨b,rfl⟩ := Fin.exists_succ_eq.mpr (show y≠0 by intro h; simp [h] at r)
  cases m
  · exact a.elim0
  · exact congrArg Fin.succ (hole_eq e s bound reg hx hy)
#print axioms TwoErasures.LineUp.same_index
end TwoErasures
