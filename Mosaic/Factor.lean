import Mosaic.Collision

/- An integer estimate for the overhead of the collision code. -/
namespace Triad.Interlace.Mosaic
noncomputable section
open scoped Classical
open Finset
variable {s a : ℕ} {I B C : Type}

theorem estimate (s n : ℕ) :
    (s+3)^n*(s+3) ≤ (s+3)*s^n + 3*n*(s+3)^n := by
  induction n
  · simp
  rename_i n ih
  have z : s ≤ s+3 := by omega
  calc
    _ = (s+3)^n*(s+3)*s + 3*(s+3)^(n+1) := by rw [pow_succ]; ring
    _ ≤ ((s+3)*s^n+3*n*(s+3)^n)*s + 3*(s+3)^(n+1) :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ ih) _
    _ = (s+3)*s^(n+1)+3*n*(s+3)^n*s+3*(s+3)^(n+1) := by rw [pow_succ]; ring
    _ ≤ (s+3)*s^(n+1)+3*n*(s+3)^n*(s+3)+3*(s+3)^(n+1) :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ z) _) _
    _ = _ := by simp only [pow_succ]; ring

theorem portion (n : ℕ) (g : s=16*n) : 13*(s+3)^n ≤ 16*s^n := by
  have z : 16*(3*n*(s+3)^n) ≤ 3*((s+3)^n*(s+3)) := by
    rw [show 16*(3*n*(s+3)^n)=3*((s+3)^n*(16*n)) by ring,← g]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < s+3)
  rw [mul_assoc,mul_assoc, mul_comm (s^n)]
  have := estimate s n
  omega

theorem factor (g : 16 ∣ s) : (s+3)^s ≤ 32*s^s := by
  obtain ⟨n,h⟩ := g
  have p := Nat.pow_le_pow_left (portion n h) 16
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,mul_comm n,← h] at p
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 13^16)
  rw [← mul_assoc]
  exact p.trans (Nat.mul_le_mul_right _ (by decide))

theorem scale (g : 16 ∣ s) :
    ((s*s+3*s)*3^s)^s * 3^(s*s) ≤ 32*((s*3^s)^s)^2 := by
  rw [show s*s+3*s=(s+3)*s by ring, mul_assoc (s+3),mul_pow, pow_mul 3 s s]
  have z := Nat.mul_le_mul_right ((s*3^s)^s) (factor g)
  apply (Nat.mul_le_mul_right _ z).trans
  rw [mul_pow s (3^s)]
  exact le_of_eq (by ring)

variable [Fintype I] (F : Faithful s a I)

theorem normalized (l : Fintype.card I=s) (g : 16 ∣ s) :
    edges (clash F) * 3^(s*s) ≤
      (Fintype.card (Arc s a))^2 * (32*(Fintype.card (Layout I s))^2) := by
  apply (Nat.mul_le_mul_right _ (edge_bound F l)).trans
  rw [mul_assoc,volume l]
  exact Nat.mul_le_mul_left _ (scale g)

theorem nonzero (q : 0 < s) (h : 0 < Fintype.card (Arc s a)) :
    0 < edges (clash F) := by
  rw [edge_count]
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp h
  let u : Layout I s := fun _ => (⟨0,q⟩,fun _ => 0)
  exact Fintype.card_pos_iff.mpr ⟨u,⟨u,x,x,rfl⟩⟩

theorem select_cells (l : Fintype.card I=s) (g : 16 ∣ s) (q : 0 < s)
    (h : 0 < Fintype.card (Arc s a)) :
    ∃ t : Finset (Layout I s), independent (clash F) t ∧
      3^(s*s) ≤ 128*(Fintype.card (Arc s a))^2*t.card := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp h
  obtain ⟨t,a1,a2⟩ := select (clash F) (nonzero F q h) (fun _ => ⟨x,x,rfl⟩) (clash_symm F)
  refine ⟨t,a1,?_⟩
  let V := Fintype.card (Layout I s)
  have z : 0 < V^2 := by
    unfold V
    rw [volume l]
    positivity
  apply Nat.le_of_mul_le_mul_left _ z
  calc
    _ ≤ 4 * edges (clash F) * t.card * 3^(s*s) := Nat.mul_le_mul_right _ a2
    _ = 4 * t.card * (edges (clash F)*3^(s*s)) := by ring
    _ ≤ 4 * t.card * ((Fintype.card (Arc s a))^2 * (32*V^2)) :=
      Nat.mul_le_mul_left _ (normalized F l g)
    _ = _ := by ring

end
end Triad.Interlace.Mosaic
