import Mosaic.Near

namespace Triad.Interlace.Mosaic
noncomputable section
open scoped Classical
open Finset
open Bypass (close)

variable {s : ℕ}

abbrev BypassStep := Color ⊕ Color
abbrev NonemptyBypassRoute :=
  BypassStep ⊕ (BypassStep × BypassStep) ⊕ (BypassStep × BypassStep × BypassStep)

def bypassRouteEnd (x : Arc s 1) : NonemptyBypassRoute → Arc s 1
  | .inl a => travel x (some a)
  | .inr (.inl (a, b)) => travel (travel x (some a)) (some b)
  | .inr (.inr (a, b, c)) => travel (travel (travel x (some a)) (some b)) (some c)

theorem nonempty_bypass_route {x y : Arc s 1} (ne : x ≠ y) (h : close x y) :
    ∃ r : NonemptyBypassRoute, bypassRouteEnd x r = y := by
  obtain ⟨i, j, p, q, r⟩ := h
  obtain ⟨a, rfl⟩ := travel_covers p
  obtain ⟨b, rfl⟩ := travel_covers q
  obtain ⟨c, rfl⟩ := travel_covers r
  cases a <;> cases b <;> cases c
  · exact (ne rfl).elim
  · exact ⟨.inl _, rfl⟩
  · exact ⟨.inl _, rfl⟩
  · exact ⟨.inr (.inl (_, _)), rfl⟩
  · exact ⟨.inl _, rfl⟩
  · exact ⟨.inr (.inl (_, _)), rfl⟩
  · exact ⟨.inr (.inl (_, _)), rfl⟩
  · exact ⟨.inr (.inr (_, _, _)), rfl⟩

theorem within_le_258 (x : Arc s 1) : (within x).card ≤ 258 := by
  have sub : within x ⊆ univ.image (bypassRouteEnd x) := by
    intro y hy
    obtain ⟨ne, h⟩ := (mem_filter.mp hy).2
    obtain ⟨r, hr⟩ := nonempty_bypass_route ne h
    exact mem_image.mpr ⟨r, mem_univ _, hr⟩
  exact (card_le_card sub).trans
    (card_image_le.trans (by simp [NonemptyBypassRoute, BypassStep, Color]))



variable {I : Type} [Fintype I]

def nearThirdCount (F : Faithful s 1 I) : ℕ :=
  ∑ x : Arc s 1, ∑ z ∈ within x, Fintype.card (List3 F x z)

theorem near_third_bound (F : Faithful s 1 I) (l : Fintype.card I = s) (g : 16 ∣ s) :
    nearThirdCount F * (3^(s*s))^2 ≤
      258 * 32768 * 729 * Fintype.card (Arc s 1)^3 * s^4 * Fintype.card (Layout I s)^3 := by
  let A := Fintype.card (Arc s 1)
  let Y := (3^(s*s))^2
  let B := 32768 * 729 * A^2 * s^4 * Fintype.card (Layout I s)^3
  calc
    nearThirdCount F * Y = ∑ x : Arc s 1, ∑ z ∈ within x, Fintype.card (List3 F x z) * Y := by
      simp only [nearThirdCount, sum_mul]
    _ ≤ ∑ x : Arc s 1, 258 * B := by
      apply sum_le_sum
      intro x hx
      calc
        _ ≤ ∑ _z ∈ within x, B := by
          apply sum_le_sum
          intro z hz
          exact bound3 F x z l g
        _ = (within x).card * B := by simp
        _ ≤ 258 * B := Nat.mul_le_mul_right _ (within_le_258 x)
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul]
      dsimp [A, B]
      ring


end
end Triad.Interlace.Mosaic
