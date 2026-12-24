-- Adapted from Jakub Halfar's L-0046 for the intermediate range. See NOTICE.
import Sharp.Threshold

open Finset

namespace TwoErasures

namespace QuotientGrid


open Census

variable {d n l k M R w G V : ℕ}

def bits (d : ℕ) := (2*d+1)^2

set_option exponentiation.threshold 550 in

theorem capacity (p : 352 ≤ d) : 2^92*bits d^13 ≤ 2^d := by
  unfold bits
  rw [←pow_mul]
  induction d, p using Nat.le_induction
  · norm_num
  · rename_i d h ih
    have growth : (2*(d+1)+1)^(2*13) ≤ 2*(2*d+1)^(2*13) := by
      apply safe_loss (by omega) (by omega)
      omega
    rw [pow_succ]
    exact (Nat.mul_le_mul_left _ growth).trans ((by ring : 2^92*(2*(2*d+1)^(2*13)) =
      2^92*(2*d+1)^(2*13)*2).trans_le (Nat.mul_le_mul_right _ ih))

set_option exponentiation.threshold 550 in

theorem capacity_full (p : 352 ≤ d) : 2^131*((d+1)^2)^13 ≤ 2^d := by
  rw [←pow_mul]
  induction d, p using Nat.le_induction
  · norm_num
  · rename_i d h ih
    have growth : (d+1+1)^(2*13) ≤ 2*(d+1)^(2*13) := by
      apply safe_loss (by omega) (by omega)
      omega
    rw [pow_succ]
    exact (Nat.mul_le_mul_left _ growth).trans ((by ring : 2^131*(2*(d+1)^(2*13)) =
      2^131*(d+1)^(2*13)*2).trans_le (Nat.mul_le_mul_right _ ih))

set_option exponentiation.threshold 550 in
theorem capacity_loose (p : 27 ≤ d) : 2^92*bits d^13 ≤ (2^d)^9 := by
  unfold bits
  rw [←pow_mul]
  induction d, p using Nat.le_induction
  · norm_num
  · rename_i d h ih
    have g : (2*(d+1)+1)^13 ≤ 2*(2*d+1)^13 := by
      apply safe_loss (by omega) (by omega)
      omega
    have growth := Nat.pow_le_pow_left g 2
    rw [mul_pow 2,←pow_mul,←pow_mul] at growth
    rw [mul_comm 2 13,pow_succ 2 d,mul_pow (2^d)]
    refine (Nat.mul_le_mul_left _ growth).trans ?_
    rw [mul_left_comm,mul_comm (2^2)]
    exact Nat.mul_le_mul ih (by decide)

theorem bits_larger (p : 27 ≤ d) : 2^11*bits d ≤ 2^d := by
  unfold bits
  induction d,p using Nat.le_induction
  · norm_num
  · rename_i d h ih
    have growth : (2*(d+1)+1)^2 ≤ 2*(2*d+1)^2 := by
      apply safe_loss (by omega) (by omega)
      omega
    rw [pow_succ 2 d]
    refine (Nat.mul_le_mul_left _ growth).trans ?_
    rw [mul_left_comm,mul_comm 2]
    exact Nat.mul_le_mul_right _ ih

theorem bits_large (p : 27 ≤ d) : 2^10*bits d ≤ 2^d :=
  (Nat.mul_le_mul_right _ (by decide : 2^10 ≤ (2:ℕ)^11)).trans (bits_larger p)

structure Regime (d n : ℕ) : Prop where
  dim : 27 ≤ d
  lo : (2^d)^d ≤ n
  hi : n<2^((d+1)^2)

/-- A factor of eight after taking the d-th root covers the gap below dimension 27. -/
structure Band (d n : ℕ) : Prop where
  dim : 27 ≤ d
  lo : (2^d)^d ≤ 2^79*n
  hi : n<2^((d+1)^2)

theorem Regime.band (g : Regime d n) : Band d n :=
  ⟨g.dim,g.lo.trans (Nat.le_mul_of_pos_left _ (by decide : 0<2^79)),g.hi⟩

theorem Band.minimum (g : Band d n) : 2^650 ≤ n := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2^79)
  refine le_trans ?_ g.lo
  rw [←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul g.dim g.dim)

theorem Band.huge (g : Band d n) : 16 ≤ n :=
  le_trans (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 4≤650)) g.minimum

theorem Band.low_power {x : ℕ} (g : Band d n) (h : 8*x^2 ≤ 2^d) :
    (x^2)^d ≤ n := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2^79)
  refine le_trans ?_ g.lo
  refine le_trans ?_ (Nat.pow_le_pow_left h d)
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ ((by decide : 2^79≤8^27).trans
    (Nat.pow_le_pow_right (by decide) g.dim))

structure Window (d n l : ℕ) : Prop extends Band d n where
  side : 4*d ≤ l
  high : ((2*l)^d)^2 ≤ n
  low : n≤2*((2*l)^d)^2

theorem window_exists (g : Regime d n) : ∃ l, Window d n l := by
  have dim := g.dim
  have h : (8*d)^2 ≤ 2^d := by
    apply le_trans _ (bits_large dim)
    unfold bits
    nlinarith
  have f : (4*d)^(2*d) ≤ n/2^(2*d) := by
    rw [Nat.le_div_iff_mul_le (by positivity),←mul_pow,show 4*d*2=8*d by ring,pow_mul]
    exact (Nat.pow_le_pow_left h d).trans g.lo
  obtain ⟨l,side,lo,hi⟩ := bracket (by omega : 0<2*d) f
  rw [Nat.le_div_iff_mul_le (by positivity),←mul_pow,mul_comm l] at lo
  rw [Nat.div_lt_iff_lt_mul (by positivity),←mul_pow,mul_comm (l+1)] at hi
  have q : (2*(l+1))^(2*d) ≤ 2*(2*l)^(2*d) := by
    apply safe_loss (by omega) (by omega)
    rw [show 2*(l+1)-2*l=2 by omega]
    omega
  have key := hi.le.trans q
  rw [mul_comm 2 d,pow_mul] at lo key
  exact ⟨l,g.band,side,lo,key⟩
#print axioms TwoErasures.QuotientGrid.window_exists

theorem Window.left (g : Window d n l) : 2^d < 8*(2*l)^2 := by
  have dim := g.dim
  have side := g.side
  have pos : 0<l := by omega
  apply (Nat.pow_lt_pow_iff_left (by omega : d ≠ 0)).mp
  refine lt_of_le_of_lt (g.lo.trans (Nat.mul_le_mul_left (2^79) g.low)) ?_
  rw [mul_pow 8 ((2*l)^2), ←pow_mul (2*l) 2 d,mul_comm 2 d,pow_mul,←mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right ((by decide : 2^79*2<8^27).trans_le
    (Nat.pow_le_pow_right (by decide) dim)) (by positivity)

theorem Window.right (g : Window d n l) : (2*l)^2 ≤ 8*2^d := by
  have dim := g.dim
  apply (Nat.pow_le_pow_iff_left (by omega : d ≠ 0)).mp
  rw [←pow_mul,mul_comm 2 d,pow_mul]
  refine g.high.trans (g.hi.le.trans ?_)
  rw [show 8=2^3 by decide, ←pow_add, ←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem Window.estimate (g : Window d n l) : n≤2^(bits d) := by
  exact g.hi.le.trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (by omega) _))

theorem Window.tie (_g : Window d n l) : 2*l^d*2^d=2*(2*l)^d := by
  rw [mul_pow]
  ring

theorem Window.count (g : Window d n l) : (64*bits d)^4 ≤ 2*l^d := by
  have dim := g.dim
  have s := g.side
  have p := bits_large dim
  have f := Nat.pow_le_pow_left (by omega : 64*bits d ≤ 2^d) 4
  rw [←pow_mul,mul_comm d 4,pow_mul] at f
  exact f.trans ((Nat.pow_le_pow_left (by norm_num; omega : 2^4 ≤ l) d).trans (by omega))
#print axioms TwoErasures.QuotientGrid.Window.count

theorem Window.lt (g : Window d n l) : 1024 ≤ bits d := by
  exact Nat.pow_le_pow_left (by have := g.dim; omega : 32 ≤ 2*d+1) 2

theorem Window.root (g : Window d n l) : (2^d)^6 ≤ (2*l)^d := by
  rw [←pow_mul,mul_comm d 6,pow_mul]
  have := g.dim
  have := g.side
  exact Nat.pow_le_pow_left (by norm_num; omega) d

theorem relaxed (e : k*V=2*G) (a : G^2 ≤ n) (p : 0 < w)
    (b : 2^10*w ≤ V) : 2*(8*k^2*(20*(w+1))) ≤ n := by
  have t : 4*(2*8*(20*(w+1))) ≤ V^2 := by
    nlinarith [Nat.pow_le_pow_left b 2]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<4)
  calc
    4*(2*(8*k^2*(20*(w+1)))) = k^2*(4*(2*8*(20*(w+1)))) := by ring
    _ ≤ k^2*V^2 := Nat.mul_le_mul_left _ t
    _ = 4*G^2 := by rw [←mul_pow,e]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ a

theorem Window.room (g : Window d n l) :
    2*(8*(2*l^d)^2*(20*(bits d+1))) ≤ n := by
  exact relaxed g.tie g.high (by have := g.lt; omega) (bits_large g.dim)
#print axioms TwoErasures.QuotientGrid.Window.room
end QuotientGrid
end TwoErasures
