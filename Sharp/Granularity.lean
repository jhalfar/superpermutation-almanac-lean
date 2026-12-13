import Sharp.Window

open Finset
namespace TwoErasures

namespace QuotientGrid

open Census

variable {d n l k M R w G V : ℕ}

theorem radix_charge (a : k≤2^w) (h : 64*w≤2^w) :
    k*(64*w)^8*(2*(9*w))^(9*w) ≤ (64*w)^(9*w) := by
  have p := Nat.mul_le_mul a (Nat.pow_le_pow_left h 8)
  rw [←pow_mul,←pow_add,show w+w*8=9*w by omega] at p
  refine (Nat.mul_le_mul_right _ p).trans ?_
  rw [←mul_pow]
  exact Nat.pow_le_pow_left (by omega) _

theorem Window.frame (g : Window d n l) : 64*bits d≤2^(bits d) := by
  have t := bits_large g.dim
  have b : d ≤ bits d := by
    exact (by omega : d≤2*d+1).trans (Nat.le_self_pow (by decide : 2≠0) _)
  exact (by omega : 64*bits d≤2^d).trans (Nat.pow_le_pow_right (by decide) b)

theorem Window.cuts (g : Window d n l) : 64*bits d≤2*l^d := by
  exact (Nat.le_self_pow (by decide : 4≠0) _).trans g.count

theorem Window.margins (g : Window d n l) (top : n≤2*M) :
    ∃ R, Margin M (2*l^d) R (64*bits d) (bits d) := by
  have small := g.room
  have big := g.lt
  have ct := g.cuts
  have kn : 2*l^d ≤ n := by
    nlinarith [Nat.zero_le ((2*l^d)^2*bits d)]
  exact radius_exists (d:=9*bits d) (by omega) g.count (by omega) (by omega) (by omega)
    (radix_charge (kn.trans g.estimate) g.frame)
#print axioms TwoErasures.QuotientGrid.Window.margins

def bucket (d l : ℕ) := 2^9*bits d*(2*l)^2

theorem Window.granularity (g : Window d n l) : 4*2^d*(64*bits d) ≤ bucket d l := by
  unfold bucket
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 g.left)).trans_eq (by ring)

theorem Window.bucket_cap (g : Window d n l) : bucket d l ≤ 2^12*bits d*2^d := by
  unfold bucket
  exact (Nat.mul_le_mul_left _ g.right).trans_eq (by ring)

theorem Window.precision (g : Window d n l) :
    2*(2*d+1) ∣ bucket d l ∧ 4*l ∣ bucket d l ∧ 8*d*(2*l)^2 < bucket d l := by
  unfold bucket bits
  refine ⟨⟨2^8*(2*d+1)*(2*l)^2,by ring⟩,⟨2^9*(2*d+1)^2*l,by ring⟩,?_⟩
  have := g.dim
  have := g.side
  have vl : 0<l := by omega
  exact Nat.mul_lt_mul_of_pos_right (by nlinarith) (by positivity)

theorem coverage {L : ℕ} (price : k*R ≤ M*(64*w)) (mn : M ≤ n) (up : n≤2*G^2)
    (tie : k*V=2*G) (a : 4*V*(64*w) ≤ L) (p : 0 < G) (q : 0 < w) (v : 0 < V) : 2*R < L*G := by
  apply Nat.lt_of_mul_lt_mul_left (a:=G)
  calc
    G*(2*R) = V*(k*R) := by rw [←mul_assoc, mul_comm G,←tie];ring
    _ ≤ V*((2*G^2)*(64*w)) := Nat.mul_le_mul_left _ (price.trans (Nat.mul_le_mul_right _ (mn.trans up)))
    _ < G*((4*V*(64*w))*G) := by nlinarith [show 0 < V*w*G^2 by positivity]
    _ ≤ G*(L*G) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ a)

theorem Window.tour_size (g : Window d n l) (mn : M ≤ n)
    (m : Margin M (2*l^d) R (64*bits d) (bits d)) : 2*R < bucket d l*(2*l)^d := by
  have dl := g.side
  have := g.dim
  have vl : 0<l := by omega
  exact coverage m.small mn g.low g.tie g.granularity (by positivity) (by have := g.lt; omega) (by positivity)
#print axioms TwoErasures.QuotientGrid.Window.tour_size
end QuotientGrid
end TwoErasures
