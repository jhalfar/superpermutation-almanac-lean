import Mosaic.Twins
import Mosaic.Near258

namespace Triad.Interlace.Mosaic
noncomputable section
open scoped Classical
open Finset
variable {s : ℕ} {I : Type} [Fintype I]

def nearSecondCount (F : Faithful s 1 I) : ℕ :=
  ∑ x : Arc s 1, ∑ z ∈ within x, Fintype.card (Twin F x z)

theorem near_second_bound (F : Faithful s 1 I) (l : Fintype.card I = s) (g : 16 ∣ s) :
    nearSecondCount F * 3^(s*s) ≤
      258 * 3456 * Fintype.card (Arc s 1)^2 * s * Fintype.card (Layout I s)^2 := by
  let A := Fintype.card (Arc s 1)
  let Y := 3^(s*s)
  let B := 3456 * A * s * Fintype.card (Layout I s)^2
  calc
    nearSecondCount F * Y = ∑ x : Arc s 1, ∑ z ∈ within x, Fintype.card (Twin F x z) * Y := by
      simp only [nearSecondCount, sum_mul]
    _ ≤ ∑ _x : Arc s 1, 258 * B := by
      apply sum_le_sum
      intro x _
      calc
        _ ≤ ∑ _z ∈ within x, B := by
          apply sum_le_sum
          intro z hz
          exact bound2 F x z l g hz
        _ = (within x).card * B := by simp
        _ ≤ 258 * B := Nat.mul_le_mul_right _ (within_le_258 x)
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul]
      dsimp [A, B]
      ring

namespace Lottery
variable {J V : Type} [Fintype J] [Fintype V] {i j k : J}

def swap2 (i j : J) (p : (J → V) × (V × V)) :=
  (Function.update (Function.update p.1 i p.2.1) j p.2.2,(p.1 i,p.1 j))

omit [Fintype J] [Fintype V] in
theorem undo2 (a : i≠j) : Function.Involutive (swap2 (V:=V) i j) := by
  rintro ⟨f,x,y⟩
  apply Prod.ext
  · funext m
    by_cases b : m=j
    · simp [swap2,b]
    by_cases c : m=i
    · simp [swap2,c,a]
    simp [swap2,b,c]
  simp [swap2,a]

def swap3 (i j k : J) (p : (J → V) × (V × V × V)) :=
  (Function.update (Function.update (Function.update p.1 i p.2.1) j p.2.2.1) k p.2.2.2,
    (p.1 i,p.1 j,p.1 k))

omit [Fintype J] [Fintype V] in
theorem undo3 (a : i≠j) (b : i≠k) (c : j≠k) :
    Function.Involutive (swap3 (V:=V) i j k) := by
  rintro ⟨f,x,y,z⟩
  apply Prod.ext
  · funext m
    by_cases p : m=k
    · simp [swap3,p]
    by_cases q : m=j
    · simp [swap3,q,c]
    by_cases r : m=i
    · simp [swap3,r,a,b]
    simp [swap3,p,q,r]
  simp [swap3,a,b,c]

theorem couple (a : i≠j) (f : V × V → ℕ) :
    (∑ p : J → V, f (p i,p j)) * (Fintype.card V)^2 =
    Fintype.card (J → V) * ∑ z, f z := by
  let e := (undo2 (V:=V) a).toPerm _
  have g := Fintype.sum_equiv e (fun x => f (x.1 i,x.1 j)) (fun x => f x.2) (fun _ => rfl)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (fun x => f x.2)] at g
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,←pow_two,←mul_sum] at g
  rw [Nat.mul_comm]
  exact g

theorem triple (a : i≠j) (b : i≠k) (c : j≠k) (f : V × V × V → ℕ) :
    (∑ p : J → V, f (p i,p j,p k)) * (Fintype.card V)^3 =
    Fintype.card (J → V) * ∑ z, f z := by
  let e := (undo3 (V:=V) a b c).toPerm _
  have g := Fintype.sum_equiv e (fun x => f (x.1 i,x.1 j,x.1 k)) (fun x => f x.2) (fun _ => rfl)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (fun x => f x.2)] at g
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,←mul_sum] at g
  rw [Nat.mul_comm,show Fintype.card V ^ 3=Fintype.card V * (Fintype.card V * Fintype.card V) by ring]
  exact g

def toll2 (f : V × V → ℕ) (p : J → V) :=
  ∑ i, ∑ j ∈ univ.erase i, f (p i,p j)

def toll3 (f : V × V × V → ℕ) (p : J → V) :=
  ∑ i, ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j, f (p i,p j,p k)

theorem joint2 (f : V × V → ℕ) :
    (∑ p : J → V, toll2 f p) * (Fintype.card V)^2 =
    Fintype.card J * (Fintype.card J - 1) * (Fintype.card (J → V) * ∑ z, f z) := by
  rw [show (∑ p : J → V, toll2 f p)=(∑ i, ∑ j ∈ univ.erase i, ∑ p : J → V, f (p i,p j)) from
    (sum_comm.trans (sum_congr rfl fun _ _ => sum_comm))]
  rw [sum_mul]
  have g (i j : J) (e : j∈univ.erase i) := couple (mem_erase.mp e).1.symm f
  have t (i : J) : (∑ j ∈ univ.erase i, ∑ p : J → V, f (p i,p j)) * (Fintype.card V)^2 = ∑ _j ∈ univ.erase i, Fintype.card (J → V) * ∑ z, f z := by
    rw [sum_mul]
    exact sum_congr rfl (g i)
  refine (sum_congr rfl (fun i _ => t i)).trans ?_
  simp [card_erase_of_mem,mul_assoc]

theorem joint3 (f : V × V × V → ℕ) :
    (∑ p : J → V, toll3 f p) * (Fintype.card V)^3 ≤
    Fintype.card J * (Fintype.card J - 1)^2 * (Fintype.card (J → V) * ∑ z, f z) := by
  let b := Fintype.card J - 1
  let U := Fintype.card (J → V) * ∑ z, f z
  have t (i j : J) (e : j∈univ.erase i) :
      (∑ k ∈ (univ.erase i).erase j, ∑ p : J → V, f (p i,p j,p k)) * (Fintype.card V)^3 ≤ b*U := by
    rw [sum_mul]
    calc
      _ = ∑ _k ∈ (univ.erase i).erase j, U := by
        apply sum_congr rfl
        intro k u
        exact triple (mem_erase.mp e).1.symm (mem_erase.mp (mem_erase.mp u).2).1.symm (mem_erase.mp u).1.symm f
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact Nat.mul_le_mul_right _ ((card_le_card (erase_subset _ _)).trans (by simp [b]))
  have h (i : J) :
      (∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j, ∑ p : J → V, f (p i,p j,p k)) * (Fintype.card V)^3 ≤ b*(b*U) := by
    rw [sum_mul]
    exact (sum_le_sum (t i)).trans (by simp [b])
  rw [show (∑ p : J → V, toll3 f p)=(∑ i, ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j, ∑ p : J → V, f (p i,p j,p k)) from
    (sum_comm.trans (sum_congr rfl fun _ _ => sum_comm.trans (sum_congr rfl fun _ _ => sum_comm))),sum_mul]
  exact (sum_le_sum fun i _ => h i).trans (by simp [b,U,mul_assoc,pow_two])

end Lottery
end
end Triad.Interlace.Mosaic
