import Sharp.Syndrome

open Finset
namespace TwoErasures

namespace QuotientGrid

variable {d s l h m L p D : ℕ}


variable {g h v w : Vec s} {x a y b : Fin s} {u : ℤ}

def combined (z : Vec s) (f : Fin s → ℤ → ℤ) (g w : Vec s) :=
  agg (fun i t => t*z i) g - agg (fun i t => t*z i) w + agg f g

theorem combined_dvd (l : Move g h x a u) (r : Move v w y b u)
    (z : Vec s) (f : Fin s → ℤ → ℤ) (mass : (m:ℤ) ∣ 1+u)
    (color : (combined z f g w : ZMod m)=↑(combined z f h v)) :
    (m:ℤ) ∣ z x-z a+(z y-z b)+change f g h := by
  have key : (m:ℤ) ∣ combined z f h v - combined z f g w := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    rw [Int.cast_sub,color,sub_self]
  have e : z x-z a+(z y-z b)+change f g h =
      combined z f h v - combined z f g w - (1+u)*(z a+z b) := by
    have A := l.weighted z
    have B := r.weighted z
    unfold change at A B
    unfold combined change
    linear_combination -A - B
  rw [e]
  exact dvd_sub key (dvd_mul_of_dvd_left mass _)

theorem drift (l : Move g h x a u) (f : Fin s → ℤ → ℤ) :
    change f g h=(if x=a then 0 else f x (h x)-f x (g x))+(f a (h a)-f a (g a)) := by
  by_cases e : x=a
  · subst x
    simp [l.alone f]
  rw [ite_eq_right e,← sum_pair (f:=fun i => f i (h i)-f i (g i)) e]
  unfold change agg
  rw [←sum_sub_distrib]
  symm
  apply sum_subset (subset_univ _)
  intro i _ ne
  simp at ne
  rw [l.stay ne.1 ne.2,sub_self]
#print axioms TwoErasures.QuotientGrid.drift

def noise (N : Path d) (g h : Vec s) (x a : Fin s) : Vec d :=
  if x=a then 0 else N (h x)-N (g x)

theorem linear_dvd (l : Move g h x a u) (r : Move v w y b u)
    (P : Points s d) (N : Path d) (mass : (m:ℤ) ∣ 1+u)
    (color : ∀ i, (combined (fun j => P j i) (fun _ z => N z i) g w : ZMod m)=
      ↑(combined (fun j => P j i) (fun _ z => N z i) h v)) (i : Fin d) :
    (m:ℤ) ∣ (P x-P a+(P y-P b)+noise N g h x a+(N (h a)-N (g a))) i := by
  have e := combined_dvd l r _ _ mass (color i)
  rw [drift l] at e
  unfold noise
  split <;> rename_i eq <;> simpa [eq,add_assoc] using e

theorem quadratic_dvd (l : Move g h x a u) (r : Move v w y b u)
    (P : Points s d) (N : Path d) (mass : (L:ℤ) ∣ 1+u)
    (color : (combined (fun i => square (P i)) (fun i z => 2*inner (P i) (N z)) g w : ZMod L)=
     ↑(combined (fun i => square (P i)) (fun i z => 2*inner (P i) (N z)) h v)) :
    (L:ℤ) ∣ square (P x)-square (P a)+(square (P y)-square (P b))+
      2*inner (P x) (noise N g h x a)+2*inner (P a) (N (h a)-N (g a)) := by
  have e := combined_dvd l r _ _ mass color
  rw [drift l] at e
  unfold noise
  split <;> rename_i eq <;> simpa [eq,inner,mul_sub,sum_sub_distrib,add_assoc] using e
#print axioms TwoErasures.QuotientGrid.quadratic_dvd
end QuotientGrid
end TwoErasures
