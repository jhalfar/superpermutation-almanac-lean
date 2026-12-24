-- Adapted from Jakub Halfar's L-0046 for the intermediate range. See NOTICE.
import Sharp.Granularity

open Finset
namespace TwoErasures

namespace QuotientGrid

open Census

variable {d n l k M R w G V : ℕ}

def taxes (d : ℕ) := 2^80*bits d^12*(2^d)^4

def overhead (d : ℕ) := 2^85*bits d^13*(2^d)^3

theorem Window.invoices (g : Window d n l) :
    16*(4*(64*bits d)^8)*(bits d+1)*
      (bucket d l^2*(2*(2*d+1))^2*(4*l)^d) ≤ taxes d*(2*l^d) := by
  have hi := g.lt
  have a : (2*(2*d+1))^2=4*bits d := by unfold bits;ring
  have b : (4*l)^d=2^d*(2*l)^d := by rw [←mul_pow,show 2*(2*l)=4*l by ring]
  rw [a,b]
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : bits d+1 ≤ 2*bits d))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left g.bucket_cap 2)))).trans
  rw [mul_pow 2 l]
  unfold taxes
  exact le_of_eq (by ring)

theorem Window.tax_pos (g : Window d n l) : 0 < taxes d := by
  unfold taxes
  have : 0 < bits d := by have := g.lt; omega
  positivity
#print axioms TwoErasures.QuotientGrid.Window.invoices

theorem Window.rate (g : Window d n l) : 2^d ≤ overhead d := by
  unfold overhead
  have : 0 < bits d := by have := g.lt; omega
  exact (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem Window.low_rate (g : Window d n l) : 2*overhead d≤(2*l)^d := by
  have a : 2^92*bits d^13 ≤ (2^d)^9 := capacity_loose g.dim
  have b : (2^d)^12 ≤ (2*l)^d := by
    rw [←pow_mul,mul_comm d 12,pow_mul]
    apply Nat.pow_le_pow_left
    have bound := (Nat.pow_le_pow_right (by decide : 0<2) (by have := g.dim;omega : 27≤d)).trans g.left.le
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    norm_num
    omega
  unfold overhead
  rw [←mul_assoc,←mul_assoc]
  refine le_trans ?_ b
  rw [show (12:ℕ)=9+3 by decide,pow_add]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (by norm_num : 2*2^85≤2^92)).trans a)

theorem width_small {q : ℕ} (a : 1 ≤ k) (b : 1 ≤ q) : (k+1)*(q+1)+3 ≤ 8*(k*q) := by
  nlinarith

theorem Window.width (g : Window d n l) :
    (2*l^d+1)*(taxes d*(2*bits d)+1)+3 ≤ (2*l)^d * overhead d := by
  have lt := g.lt
  have ct := g.cuts
  have p := g.tax_pos
  apply (width_small (by omega : 1≤2*l^d) (Nat.mul_pos p (by omega : 0<2*bits d))).trans_eq
  rw [mul_pow 2 l]
  unfold overhead taxes
  ring
#print axioms TwoErasures.QuotientGrid.Window.width

def divisor (d l : ℕ) := (2*l)^d / overhead d

theorem Window.rate_pos (g : Window d n l) : 0 < overhead d :=
  lt_of_lt_of_le (by positivity) g.rate

theorem Window.start (g : Window d n l) : 2 ≤ divisor d l :=
  (Nat.le_div_iff_mul_le g.rate_pos).mpr g.low_rate

theorem Window.end_count (g : Window d n l) : divisor d l≤2*l^d := by
  have e := Nat.div_mul_le_self ((2*l)^d) (overhead d)
  apply Nat.le_of_mul_le_mul_right _ g.rate_pos
  exact e.trans ((by have := g.tie; omega : (2*l)^d ≤ 2*l^d*2^d).trans (Nat.mul_le_mul_left _ g.rate))

theorem Window.usable (g : Window d n l) :
    divisor d l*((2*l^d+1)*(taxes d*(2*bits d)+1)+3) ≤ n := by
  refine (Nat.mul_le_mul_left _ g.width).trans (le_trans ?_ g.high)
  rw [←mul_assoc,mul_right_comm,sq]
  exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

theorem Window.stage (g : Window d n l)
    (s : ∀ M, n≤2*M → M ≤ n → 2*l^d+1 ∣ M → Supply M (2*l^d) (taxes d)) :
    Upper n (24/divisor d l) := by
  have ct := g.cuts
  have big := g.lt
  have wide : 2*(2*l^d+1)^2 ≤ n := by
    have room := g.room
    have ord : 4≤2*l^d := by omega
    generalize 2*l^d = k at room ord ⊢
    nlinarith [Nat.zero_le (k^2*bits d)]
  refine assemble_upper (by omega) wide g.tax_pos g.start g.end_count g.usable ?_ s
  rw [mul_comm 2 (bits d),pow_mul]
  exact Nat.pow_le_pow_left g.estimate 2
#print axioms TwoErasures.QuotientGrid.Window.stage
end QuotientGrid
end TwoErasures
