import Sharp.Threshold

open Finset

namespace TwoErasures

namespace QuotientGrid


open Census

variable {d n l k M R w G V : ℕ}

def bits (d : ℕ) := (2*d+1)^2

set_option exponentiation.threshold 550 in

theorem capacity_full (p : 512 ≤ d) : 2^131*bits d^13 ≤ 2^d := by
  unfold bits
  rw [←pow_mul]
  induction d, p using Nat.le_induction
  · norm_num
  · rename_i d h ih
    have growth : (2*(d+1)+1)^(2*13) ≤ 2*(2*d+1)^(2*13) := by
      apply safe_loss (by omega) (by omega)
      omega
    rw [pow_succ]
    exact (Nat.mul_le_mul_left _ growth).trans ((by ring : 2^131*(2*(2*d+1)^(2*13)) =
      2^131*(2*d+1)^(2*13)*2).trans_le (Nat.mul_le_mul_right _ ih))

theorem capacity (p : 512 ≤ d) : 2^92*bits d^13 ≤ 2^d := by
  exact (Nat.mul_le_mul_right _ (by norm_num : 2^92 ≤ 2^131)).trans (capacity_full p)

theorem bits_large (p : 512 ≤ d) : 2^10*bits d ≤ 2^d := by
  apply le_trans _ (capacity p)
  exact Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (by decide : 13 ≠ 0) _)
#print axioms TwoErasures.QuotientGrid.capacity

structure Regime (d n : ℕ) : Prop where
  dim : 512 ≤ d
  lo : (2^d)^d ≤ n
  hi : n<2^((d+1)^2)

structure Window (d n l : ℕ) : Prop extends Regime d n where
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
  exact ⟨l,g,side,lo,key⟩
#print axioms TwoErasures.QuotientGrid.window_exists

theorem Window.left (g : Window d n l) : 2^d ≤ 2*(2*l)^2 := by
  have dim := g.dim
  apply (Nat.pow_le_pow_iff_left (by omega : d ≠ 0)).mp
  refine g.lo.trans (g.low.trans ?_)
  rw [mul_pow 2 ((2*l)^2), ←pow_mul (2*l) 2 d,mul_comm 2 d,pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)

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
  exact (show 1024≤2*d+1 by have := g.dim; omega).trans (Nat.le_self_pow (by decide : 2≠0) _)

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
