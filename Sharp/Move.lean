import Sharp.Kernel

open Finset
namespace TwoErasures

variable {s : ℕ}

def Move (g h : Vec s) (x a : Fin s) (u : ℤ) : Prop :=
  ∀ i, h i - g i = (if i=x then 1 else 0) + (if i=a then u else 0)

def agg (f : Fin s → ℤ → ℤ) (g : Vec s) : ℤ := ∑ i, f i (g i)
def change (f : Fin s → ℤ → ℤ) (g h : Vec s) : ℤ := agg f h - agg f g

namespace Move
variable {g h : Vec s} {x a : Fin s} {u : ℤ}

theorem stay (m : Move g h x a u) {i : Fin s} (hx : i ≠ x) (ha : i≠a) : h i=g i := by
  exact sub_eq_zero.mp (by simpa [hx,ha] using m i)

theorem step (m : Move g h x a u) (ne : x≠a) : h x=g x+1 := by
  have e := m x
  simp [ne] at e
  omega

theorem weighted (m : Move g h x a u) (w : Vec s) :
    change (fun i z => z*w i) g h = w x + u*w a := by
  unfold change agg
  rw [← sum_sub_distrib]
  simp_rw [←sub_mul,m _,add_mul]
  simp [sum_add_distrib,ite_mul]

theorem mass (m : Move g h x a u) : change (fun _ z => z) g h = 1+u := by
  simpa using m.weighted (fun _ => 1)

theorem observed (m : Move g h x a u) (f : Fin s → ℤ → ℤ)
    (erased : ∀ z, f a z=0) :
    change f g h = f x (h x) - f x (g x) := by
  unfold change agg
  rw [← sum_sub_distrib]
  refine sum_eq_single x ?_ (by simp)
  intro i _ ne
  by_cases e : i=a
  · simp [e,erased]
  · rw [m.stay ne e,sub_self]

theorem bounded {Q : ℤ} (m : Move g h x a u) (f : Fin s → ℤ → ℤ)
    (lo : ∀ i, |f i (g i)| ≤ Q) (hi : ∀ i, |f i (h i)| ≤ Q) :
    |change f g h| ≤ 4*Q := by
  let w (i : Fin s) := f i (h i) - f i (g i)
  have b (i) : |w i|≤2*Q := by
    have := abs_sub (f i (h i)) (f i (g i))
    unfold w
    linarith [lo i,hi i]
  have d : change f g h = ∑ i ∈ ({x,a} : Finset _), w i := by
    unfold change agg
    rw [← sum_sub_distrib]
    symm
    apply sum_subset (subset_univ _)
    intro i _ he
    simp at he
    unfold w
    rw [m.stay he.1 he.2,sub_self]
  rw [d]
  by_cases e : x=a
  · simpa [e] using (show |w a|≤4*Q by linarith [b a, abs_nonneg (w a)])
  · rw [sum_insert (by simpa using e),sum_singleton]
    linarith [b x,b a,abs_add_le (w x) (w a)]

theorem finish (m : Move g h a a u) (eq : h a=g a) : h=g := by
  funext i
  by_cases c : i=a
  · exact c.symm ▸ eq
  · exact m.stay c c

end Move

variable {T : ℕ}

def ramp (j : Fin T) (z : ℤ) : ℤ := (z+(j.val:ℤ)) % T

theorem ramp_bounds (j : Fin T) (z : ℤ) : 0 ≤ ramp j z ∧ ramp j z < T := by
  have pos : (0:ℤ)<T := by have := j.isLt; omega
  exact ⟨Int.emod_nonneg _ pos.ne', Int.emod_lt_of_pos _ pos⟩

theorem ramp_exception (j : Fin T) (z : ℤ)
    (miss : ramp j (z+1)≠ramp j z+1) : ramp j z+1=T := by
  have p : 0<(T:ℤ) := by have := j.isLt; omega
  have b := ramp_bounds j z
  by_contra ne
  apply miss
  unfold ramp at *
  rw [show z+1+↑j.val=z+↑j.val+1 by ring,Int.add_emod]
  rw [Int.emod_eq_of_lt (by decide : (0:ℤ)≤1) (by omega)]
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem ramp_unique (z : ℤ) (i j : Fin T) (eq : ramp i z = ramp j z) : i=j := by
  have e : z+(i.val:ℤ) ≡ z+(j.val:ℤ) [ZMOD (T:ℤ)] := eq
  have h := Int.ModEq.add_left_cancel (Int.ModEq.refl z) e
  unfold Int.ModEq at h
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at h
  omega

theorem ramp_good (pos : 0<T) (z : ℤ) :
    ∃ b : Fin T, ∀ j : Fin T, j≠b → ramp j (z+1) = ramp j z+1 := by
  by_cases e : ∃ b : Fin T, ramp b z+1=T
  · obtain ⟨b,h⟩ := e
    refine ⟨b,fun j ne => ?_⟩
    by_contra miss
    have := ramp_exception j z miss
    exact ne (ramp_unique z j b (by omega))
  · push Not at e
    exact ⟨⟨0,pos⟩,fun j _ => by_contra fun h => e j (ramp_exception j z h)⟩
end TwoErasures
