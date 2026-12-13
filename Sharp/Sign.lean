import Sharp.Gap
import Sharp.ContourBase
import Mathlib.GroupTheory.Perm.Sign

open Finset CoefficientTwoPrecision CoefficientTwoPrecision.FiniteRoles

namespace TwoErasures

variable {k M : ℕ}

abbrev Place (k : ℕ) := Equiv.Perm (Role k)

open Equiv.Perm

theorem pool (k : ℕ) : ∃ E : Finset (Place k), (k+1).factorial ≤ 2*E.card ∧
    ∀ A ∈ E, ∀ B ∈ E, sign A=sign B := by
  let E (s : ℤˣ) : Finset (Place k) := univ.filter (fun A => sign A=s)
  have union : E 1 ∪ E (-1) = univ := by ext a; simp [E,Int.units_eq_one_or a.sign]
  have card := card_union_le (E 1) (E (-1))
  rw [union,card_univ,show Fintype.card (Place k)=(k+1).factorial by simp [Place,Role,Fintype.card_perm]] at card
  obtain ⟨s,hs⟩ : ∃ s, (k+1).factorial ≤ 2*(E s).card := by
    rcases le_total (E 1).card (E (-1)).card with a|a <;> [exact ⟨-1,by omega⟩; exact ⟨1,by omega⟩]
  exact ⟨E s,hs,fun A a B b => (mem_filter.mp a).2.trans (mem_filter.mp b).2.symm⟩

theorem one_left (F G : Place k) (p : Role k) (ok : ∀ i, i≠p → F i=G i) : F=G := by
  ext1 i
  obtain ⟨j,e⟩ := G.surjective (F i)
  by_cases a : i=p
  · by_cases b : j=p
    · rw [←e,a,b]
    exact False.elim (b ((F.injective ((ok j b).trans e)).trans a))
  exact ok i a

/-- The two remaining places are decided by the sign, as in L-0045, Arrow.agree. -/

theorem two_left (F G : Place k) (a : Fin k) (sg : sign F=sign G)
    (ok : ∀ i, i≠a → F (some i)=G (some i)) : F=G := by
  by_cases h : F none=G none
  · apply one_left F G (some a)
    rintro (_|i) n
    · exact h
    exact ok _ (fun t => n (t ▸ rfl))
  obtain ⟨j,hj⟩ := crossed (Ne.symm h)
  have ja : j=a := by
    by_contra v
    have := F.injective ((ok j v).trans hj)
    contradiction
  subst j
  have eq : F=update a G := by
    apply one_left F _ (some a)
    rintro (_|i) n
    · exact (update_mobile a G |>.trans hj).symm
    have d : i≠a := fun t => n (t ▸ rfl)
    rw [ok i d,update_other a i G d]
  rw [eq,update,sign_trans,sign_swap (by simp)] at sg
  have bad : (-1:ℤˣ)=1 := mul_left_cancel (sg.trans (mul_one _).symm)
  norm_num at bad

theorem exec_sign (A : Place k) (W : List (Fin k)) :
    sign (execute W A)=sign A*(-1)^W.length := by
  induction W generalizing A
  · simp [execute]
  rename_i i W ih
  rw [execute,ih,List.length_cons,update,sign_trans,sign_swap (by simp),pow_succ',mul_assoc]

theorem exec_inj (W : List (Fin k)) {A B : Place k} (h : execute W A=execute W B) : A=B := by
  induction W generalizing A B
  · exact h
  rename_i i W ih
  have g : update i A=update i B := ih h
  ext1 j
  obtain ⟨x,e⟩ := (Equiv.swap none (some i)).surjective j
  rw [←e]; exact DFunLike.congr_fun g x

theorem sign_parity (a b : ℕ) (h : a%2=b%2) : (-1:ℤˣ)^a=(-1)^b := by
  have t (n : ℕ) : (-1:ℤˣ)^n=(-1)^(n%2) := by
    nth_rw 1 [←Nat.mod_add_div n 2]
    rw [pow_add,pow_mul]
    norm_num
  rw [t a,t b,h]

def front (hk : 0 < k) (n : ℕ) : Fin k := (⟨n%k,Nat.mod_lt n hk⟩ : Fin k).rev

theorem even_front (hk : 0 < k) (div : 2 ∣ k) (n m : ℕ)
    (e : ¬Apart (front hk n) (front hk m)) : n%2=m%2 := by
  rw [←Nat.mod_mod_of_dvd n div,←Nat.mod_mod_of_dvd m div]
  have p := Nat.mod_lt n hk
  have t := Nat.mod_lt m hk
  simp only [Apart,front,Fin.val_rev,not_not,ne_eq] at e
  omega

open PositiveParking

def atTime (M n : ℕ) (A : Place k) : Place k :=
  (Equiv.optionCongr Fin.revPerm).trans
    (execute ((repeatWord M (List.finRange k)).take n) A)

theorem at_inj (M n : ℕ) {A B : Place k} (h : atTime M n A=atTime M n B) : A=B := by
  apply exec_inj ((repeatWord M (List.finRange k)).take n)
  ext1 i
  obtain ⟨j,rfl⟩ := (Equiv.optionCongr Fin.revPerm).surjective i
  exact DFunLike.congr_fun h j

variable {A B : Place k} {n m : ℕ}

theorem signs (h : sign A=sign B) (a : n < M*k) (b : m < M*k) (p : n%2=m%2) :
    sign (atTime M n A)=sign (atTime M m B) := by
  simp only [atTime,sign_trans,exec_sign,List.length_take,length_repeatWord,List.length_finRange,
    min_eq_left a.le,min_eq_left b.le,sign_parity n m p,h]

theorem from_matches (hk : 0 < k) {F G H : Place k} (sg : sign F=sign H)
    (diag : ∀ i j, Matches F G i j → i=j)
    (good : ∀ i, Matches F G i i → F (some i)=H (some i)) : F=H := by
  let a := (F.symm (G none)).getD ⟨0,hk⟩
  apply two_left F H a sg
  intro i hi
  have ne : F (some i)≠G none := by
    intro h
    apply hi
    simp [a,←h]
  obtain ⟨j,h⟩ := right_match ne
  exact good i ((diag i j h).symm ▸ h)

theorem apart_front (hk : 0 < k) (div : 2 ∣ k) (h : sign A=sign B)
    (a : n < M*k) (b : m < M*k)
    (diag : ∀ i j, Matches (atTime M n A) (atTime M m B) i j → i=j)
    (diff : atTime M n A none ≠ atTime M m B none) : Apart (front hk n) (front hk m) := by
  by_contra v
  have eq := from_matches hk (signs h a b (even_front hk div n m v)) diag (fun _ u => u)
  exact diff (DFunLike.congr_fun eq none)
#print axioms TwoErasures.apart_front
end TwoErasures
