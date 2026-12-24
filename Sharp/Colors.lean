-- Adapted from Jakub Halfar's L-0046 for the intermediate range. See NOTICE.
import Sharp.Tour

open Finset
namespace TwoErasures

namespace QuotientGrid

variable {d s l h m L E p D : ℕ}

def tint (K : Scheme s d l L E D) (g : Vec (2*s)) := K.color (g ∘ left) (g ∘ right)

theorem twin (K : Scheme s d l L E D)
    {g z : Vec (2*s)} (vg : Valid D g) (vz : Valid D z)
    (e : tint K g=tint K z)
    {x y a b : Fin s} {u : ℤ} (ab : Next a b)
    (m : Move (g ∘ left) (z ∘ left) x a u)
    (n : Move (z ∘ right) (g ∘ right) y b u) : g=z := by
  obtain ⟨f,w⟩ := decode K (fun i => vg (left i)) (fun i => vz (left i))
    m n ab e
  funext i
  rcases splitIndex i with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact congrFun f j
  · exact congrFun w.symm j

variable (K : Scheme s d l L E D)
  {g z : Vec (2*s)} (vg : Valid D g) (vz : Valid D z)
  (eq : tint K g=tint K z)
include vg vz eq in

theorem recover_mix {x y a b : Fin s} {u : ℤ} (ab : Next a b)
    (diff : Mix g z x y a b u) : g=z := by
  refine twin K vg vz eq (x:=x) (y:=y) (u:=u) ab ?_ ?_
  · intro i
    simpa [err,mul_ite] using diff (left i)
  · intro i
    have e := diff (right i)
    simp [err,mul_ite] at e
    simp only [Function.comp_apply]
    omega
include vg vz eq in

theorem recover_even {x y : Fin s} (diff : Exchange g z (left x) (left y)) : g=z := by
  refine twin K vg vz eq (x:=x) (y:=y) (u:=-1) (a:=y) (b:=y) (Or.inl rfl) ?_ ?_
  · intro i
    simpa [err,sub_eq_add_neg,apply_ite Neg.neg] using diff (left i)
  · intro i
    have e := diff (right i)
    simp [err] at e
    simp only [Function.comp_apply,sub_eq_zero.mp e,sub_self]
    split <;> decide
include vg vz eq in

theorem recover_odd {x y : Fin s} (diff : Exchange g z (right x) (right y)) : g=z := by
  refine twin K vg vz eq (x:=x) (y:=y) (u:=-1) (a:=x) (b:=x) (Or.inl rfl) ?_ ?_
  · intro i
    have e := diff (left i)
    simp [err] at e
    simp only [Function.comp_apply,sub_eq_zero.mp e,sub_self]
    split <;> decide
  · intro i
    have e := diff (right i)
    simp [err] at e
    simp only [Function.comp_apply]
    split_ifs at * <;> omega
include vg vz eq in

theorem recover_single {x y : Fin (2*s)} (diff : Exchange g z x y) : g=z := by
  rcases splitIndex x with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases splitIndex y with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact recover_even K vg vz eq diff
  · apply recover_mix K vg vz eq (x:=i) (y:=j) (u:=0) (a:=i) (b:=i) (Or.inl rfl)
    simpa [Mix,Exchange] using diff
  · symm
    apply recover_mix K vz vg eq.symm (x:=j) (y:=i) (u:=0) (a:=i) (b:=i) (Or.inl rfl)
    intro l
    have := diff l
    omega
  · exact recover_odd K vg vz eq diff

theorem narrow_coloring (p : 0 < l) (c : s ≤ l^d) (cap : D < L*(2*l)^d) (h1 : pilotSize d ∣ L)
    (h2 : 4*l ∣ L) (h3 : 2*d*l^2 < E) (q : E ∣ L) :
    ∃ (C : Type) (_ : Fintype C) (f : Vec (2*s) → C),
      Fintype.card C ≤ L*E*pilotSize d^2*(4*l)^d ∧ Detected s D f := by
  let _ : NeZero l := ⟨p.ne'⟩
  let _ : NeZero L := ⟨by intro h; rw [h,zero_mul] at cap; omega⟩
  let _ : NeZero E := ⟨by omega⟩
  let K := build p c cap h1 h2 h3 q
  refine ⟨Shade d l L E,inferInstance,tint K,(shade_count _ _ _ _).le,?_⟩
  intro g z vg vz eq
  exact ⟨fun _ _ => recover_single K vg vz eq, fun _ _ _ _ _ => recover_mix K vg vz eq⟩

theorem coloring (p : 0 < l) (c : s ≤ l^d) (cap : D < L*(2*l)^d) (h1 : pilotSize d ∣ L)
    (h2 : 4*l ∣ L) (h3 : 8*d*(2*l)^2 < L) :
    ∃ (C : Type) (_ : Fintype C) (f : Vec (2*s) → C),
      Fintype.card C ≤ channels d l L ∧ Detected s D f := by
  have room : 2*d*l^2 < L := by nlinarith
  unfold channels
  rw [pow_two L]
  exact narrow_coloring p c cap h1 h2 room (dvd_refl _)

#print axioms TwoErasures.QuotientGrid.narrow_coloring
#print axioms TwoErasures.QuotientGrid.coloring
end QuotientGrid
end TwoErasures
