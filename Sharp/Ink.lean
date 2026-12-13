import Sharp.Furnish

open Finset
namespace TwoErasures

variable {t d h s D : ℕ}

instance pilot_ne (t) : NeZero (pilot t) := ⟨by unfold pilot; omega⟩
instance modulus_ne (t) : NeZero (modulus t) := ⟨by unfold modulus; omega⟩

abbrev Ink (t d h : ℕ) := Color (t+2) d (height t h) (pilot t)

def budget (t d h : ℕ) :=
  let T := t+2
  let U := height t h
  pilot t*((pilot t^d)^T*
    (modulus T * (modulus T * (modulus (firstSize T U)^d * modulus (secondSize T U d))))^T)

theorem ink_count (t d h : ℕ) : Fintype.card (Ink t d h) = budget t d h := by
  simp [Ink,Color,Patch,Fintype.card_prod,ZMod.card,budget]

theorem modulus_le (a h : ℕ) (p : 0<h) : modulus (a*h) ≤ modulus a * h := by
  unfold modulus
  rw [←Nat.mul_assoc,add_mul,one_mul]
  omega

theorem ink_bound (t d h : ℕ) (p : 0<h) :
    Fintype.card (Ink t d h) ≤ budget t d 1 * h^((d+2)*(t+2)) := by
  rw [ink_count]
  have a : modulus (firstSize (t+2) (height t h)) ≤
      modulus (firstSize (t+2) (height t 1))*h := by
    simpa [firstSize,height,Nat.mul_assoc] using modulus_le (firstSize (t+2) (height t 1)) h p
  have b : modulus (secondSize (t+2) (height t h) d) ≤
      modulus (secondSize (t+2) (height t 1) d)*h^2 := by
    simpa [secondSize,height,Nat.mul_assoc,mul_pow] using
      modulus_le (secondSize (t+2) (height t 1) d) (h^2) (by positivity)
  dsimp only [budget]
  have L := Nat.pow_le_pow_left a d
  have R := Nat.mul_le_mul L b
  rw [mul_pow,Nat.mul_mul_mul_comm] at R
  rw [pow_mul h,pow_add h]
  simp only [Nat.mul_assoc,←mul_pow]
  gcongr _ * (_ * (_ * (_ * ?_))) ^ _
  simpa only [Nat.mul_assoc] using R
end TwoErasures
