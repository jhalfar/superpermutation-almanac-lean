-- Adapted from Jakub Halfar's L-0046 for the intermediate range. See NOTICE.
import Sharp.Resolution

open Finset
namespace TwoErasures

namespace QuotientGrid

variable {d s l h m L E p D : ℕ}

open Sweep.Grid

def place (i : Fin s) : ℕ := min i.val (s-1-i.val)

def tag (i : Fin s) : ℤ := if 2*i.val < s then 0 else 1

theorem place_lt (c : s ≤ l^d) (i : Fin s) : place i < l^d := by
  unfold place
  omega

theorem place_inj (pos : 0 < l) (c : s ≤ l^d) (i j : Fin s)
    (e : point l d (place i)=point l d (place j)) (t : tag i=tag j) : i=j := by
  have h := point_inj pos (place_lt c i) (place_lt c j) e
  unfold place at h
  unfold tag at t
  split_ifs at t <;> omega

theorem place_step (pos : 0 < l) (c : s ≤ l^d) (i j : Fin s)
    (adj : Next i j) : square (point l d (place j)-point l d (place i)) ≤ 1 := by
  have cases : place i=place j ∨ place i=place j+1 ∨ place j=place i+1 := by
    unfold place
    unfold Next at adj
    omega
  rcases cases with a|a|a
  · simp [a]
  · have e := step pos (place j) (d:=d) (a ▸ place_lt c i)
    rw [a]
    have q (z w : Vec d) : square (z-w)=square (w-z) := by
      apply sum_congr rfl
      intro r _
      simp only [Pi.sub_apply,sub_sq_comm (z r) (w r)]
    rw [q]
    exact e.le
  · rw [a]
    exact (step pos (place i) (d:=d) (a ▸ place_lt c j)).le
#print axioms TwoErasures.QuotientGrid.place_step

def tour (l d L : ℕ) (z : ℤ) := point (2*l) d (z.toNat/L)

theorem tour_lt (cap : D < L*(2*l)^d) {z : ℤ} (hz : z ≤ D) : z.toNat/L<(2*l)^d := by
  have pos : 0 < L := Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le D) cap)
  rw [Nat.div_lt_iff_lt_mul pos, mul_comm ((2*l)^d)]
  exact lt_of_le_of_lt (by omega) cap

theorem tour_step (p : 0 < l) (cap : D < L*(2*l)^d) (z : ℤ)
    (lo : 0 ≤ z) (hi : z+1 ≤ D) : square (tour l d L (z+1)-tour l d L z) ≤ 1 := by
  have h := tour_lt cap hi
  have f : (z+1).toNat = z.toNat+1 := by omega
  unfold tour
  rw [f,Nat.succ_div] at h ⊢
  split_ifs at h ⊢
  · exact (step (by omega : 0<2*l) _ h).le
  · simp

theorem tour_recover (p : 0 < l) (cap : D < L*(2*l)^d) (z y : ℤ)
    (lo : 0 ≤ z) (hi : z ≤ D) (lo' : 0 ≤ y) (hi' : y ≤ D)
    (dv : (L:ℤ) ∣ y-z) (e : tour l d L y=tour l d L z) : y=z := by
  have q := point_inj (by omega : 0<2*l) (tour_lt cap hi') (tour_lt cap hi) e
  have eq : z%(L:ℤ)=y%(L:ℤ) := Int.modEq_iff_dvd.mpr dv
  have same : z.toNat%L=y.toNat%L := by
    apply Int.ofNat_injective
    change ((z.toNat%L:ℕ):ℤ)=↑(y.toNat%L)
    rw [Int.natCast_emod,Int.natCast_emod,Int.toNat_of_nonneg lo,Int.toNat_of_nonneg lo',eq]
  have a := Nat.div_add_mod y.toNat L
  rw [q,← same,Nat.div_add_mod] at a
  omega
#print axioms TwoErasures.QuotientGrid.tour_recover

def build (p : 0 < l) (c : s ≤ l^d) (cap : D < L*(2*l)^d) (h1 : pilotSize d ∣ L)
    (h2 : 4*l ∣ L) (h3 : 2*d*l^2 < E) (q : E ∣ L) : Scheme s d l L E D where
  P i := point l d (place i)
  t := tag
  N := tour l d L
  pos := p
  pilot := h1
  address := h2
  quot := q
  lift := h3
  index i := bounds p _
  bit i := by unfold tag; split <;> omega
  injective := place_inj p c
  near := place_step p c
  image _ := bounds (by omega : 0<2*l) _
  step := tour_step p cap
  recover := tour_recover p cap

def channels (d l L : ℕ) := L^2*pilotSize d^2*(4*l)^d
instance pilotSize_ne (d) : NeZero (pilotSize d) := ⟨by unfold pilotSize; omega⟩

theorem shade_count (d l L E : ℕ) [NeZero l] [NeZero L] [NeZero E] :
    Fintype.card (Shade d l L E) = (L*E)*pilotSize d^2*(4*l)^d := by
  simp [Shade,Fintype.card_prod,ZMod.card]
  ring
#print axioms TwoErasures.QuotientGrid.build
#print axioms TwoErasures.QuotientGrid.shade_count
end QuotientGrid
end TwoErasures
