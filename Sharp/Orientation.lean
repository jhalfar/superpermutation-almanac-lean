import Sharp.Coloring

open Finset

namespace TwoErasures

variable {k s D : ℕ}

def Apart (x y : Fin k) : Prop := x.val % 2 ≠ y.val % 2

def Adjacent (a b : Fin k) : Prop :=
  a.val+1=b.val ∨ b.val+1=a.val ∨ (a.val+1=k ∧ b.val=0) ∨ (b.val+1=k ∧ a.val=0)

theorem orient_pair {a b : Fin (2*s)} (e : Apart a b) :
    (∃ i j : Fin s, a=left i ∧ b=right j) ∨ ∃ i j : Fin s, a=right j ∧ b=left i := by
  rcases splitIndex a with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases splitIndex b with ⟨j,rfl⟩|⟨j,rfl⟩
  · simp [Apart,left] at e
  · exact Or.inl ⟨i,j,rfl,rfl⟩
  · exact Or.inr ⟨j,i,rfl,rfl⟩
  · simp [Apart,right] at e

theorem adjacent_orient {a b : Fin (2*s)} (e : Adjacent a b) :
    ∃ i j : Fin s, Next i j ∧ (a=left i ∧ b=right j ∨ a=right j ∧ b=left i) := by
  have apart : Apart a b := by unfold Adjacent at e; unfold Apart; omega
  rcases orient_pair apart with ⟨i,j,rfl,rfl⟩|⟨i,j,rfl,rfl⟩
  · refine ⟨i,j,?_,Or.inl ⟨rfl,rfl⟩⟩
    simp only [Adjacent,left,right] at e
    unfold Next
    omega
  · refine ⟨i,j,?_,Or.inr ⟨rfl,rfl⟩⟩
    simp only [Adjacent,left,right] at e
    unfold Next
    omega

def Conflict (g z : Vec k) (x y a b : Fin k) (u : ℤ) :=
  ∀ i, z i-g i = err x i-err y i + u*(err a i-err b i)

theorem conflict_cut {g z : Vec k} {x y a b : Fin k}
    (ne : a≠b) (bal : ∑ i, g i = ∑ i, z i)
    (ord : ∀ i, i≠a → i≠b → z i-g i=err x i-err y i) : ∃ u, Conflict g z x y a b u := by
  let w (i) := z i-g i-(err x i-err y i)
  have off (i) (ha : i≠a) (hb : i≠b) : w i=0 := sub_eq_zero.mpr (ord i ha hb)
  have total : ∑ i, w i = 0 := by
    simp [w,err,sum_sub_distrib,bal]
  have zero : w a + w b=0 := by
    rw [←sum_pair ne]
    refine Eq.trans (sum_subset (subset_univ _) ?_) total
    intro i _ h
    simp at h
    exact off i h.1 h.2
  refine ⟨w a,?_⟩
  intro i
  by_cases ha : i=a
  · subst i
    simp [err,ne,w]
  by_cases hb : i=b
  · subst i
    simp [err,ne.symm]
    unfold w at *
    unfold err at *
    omega
  · simp [ord i ha hb,err,ha,hb]

variable {C : Type} {f : Vec (2*s) → C} {g z : Vec (2*s)}
    {x y a b : Fin (2*s)} {u : ℤ}

theorem Detected.oriented (h : Detected s D f) (vg : Valid D g) (vz : Valid D z)
    (col : f g=f z) (ab : Adjacent a b) {i j : Fin s}
    (diff : Conflict g z (left i) (right j) a b u) : g=z := by
  obtain ⟨l,r,n,flip⟩ := adjacent_orient ab
  rcases flip with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (h g z vg vz col).2 i j l r u n diff
  · apply (h g z vg vz col).2 i j l r (-u) n
    intro m
    rw [diff m]
    ring

theorem Detected.conflict (h : Detected s D f) (vg : Valid D g) (vz : Valid D z)
    (col : f g=f z) (xy : Apart x y) (ab : Adjacent a b)
    (diff : Conflict g z x y a b u) : g=z := by
  rcases orient_pair xy with ⟨i,j,rfl,rfl⟩|⟨i,j,rfl,rfl⟩
  · exact h.oriented vg vz col ab diff
  · symm
    apply h.oriented vz vg col.symm ab (i:=i) (j:=j) (u := -u)
    intro m
    linear_combination -(diff m)

theorem Detected.cut (h : Detected s D f) (vg : Valid D g) (vz : Valid D z)
    (col : f g=f z) (xy : Apart x y) (ab : Adjacent a b)
    (bal : ∑ i, g i = ∑ i, z i)
    (ord : ∀ i, i≠a → i≠b → z i-g i=err x i-err y i) : g=z := by
  have ne : a≠b := by unfold Adjacent at ab; omega
  obtain ⟨w,e⟩ := conflict_cut ne bal ord
  exact h.conflict vg vz col xy ab e
#print axioms TwoErasures.Detected.cut
end TwoErasures
