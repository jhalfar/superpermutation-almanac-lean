-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.PayHeights

/-! Convert the actual track index and word length to an integral
ternary width. Keep the actual number of tracks in the conditioning penalty. -/
namespace Barrier.Lift.Growth
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring _root_.Barrier.Lift.Layout
open scoped Classical
set_option synthInstance.maxSize 4096
variable {S H n j i k l h g t B : ℕ} {b d m : Width} {K : Arity} {c : Config}

structure RoomFor (S x n T : ℕ) : Prop where
  room : 3*x ≤ T^7
  scale : T^10 ≤ n
  square : T^21*3^197 ≤ n^2
  short : 3*x ≤ T^2*3^(11*S+251)
  many : 3^(14*(S-24)+105+240*min (S-24) 1) ≤ T

variable {x T : ℕ}

theorem minimum_width (S : ℕ) :
    2*(16*S+92+(11*S+251)) ≤ (14*(S-24)+105+240*min (S-24) 1)*17+197 := by omega

theorem bucket (base : 24≤S) (p : 0 < x) (c : RoomFor S x n T) :
    ∃ B, x*3^B ≤ n ∧ n<3*x*3^B ∧ n^4≤3^(5*(B+(11*S+251))) ∧
      16*S+92 ≤ B ∧ (S=24 ∨ 100*S≤B) ∧ n^4*T≤T^9*3^(4*(B+(11*S+251))) := by
  have pos : 0 < T := lt_of_lt_of_le (Nat.pow_pos (by decide)) c.many
  have h : 3*x ≤ n := c.room.trans ((Nat.pow_le_pow_right pos (by decide : 7≤10)).trans c.scale)
  let P j := n < x*3^j
  have u : ∃ j, P j := by
    refine ⟨n,?_⟩
    exact Nat.lt_two_pow_self.trans_le ((Nat.pow_le_pow_left (by decide : 2≤3) n).trans
      (Nat.le_mul_of_pos_left _ p))
  have r : 0 < Nat.find u := by
    have e := Nat.find_spec u
    by_contra t
    rw [show Nat.find u=0 by omega] at e
    unfold P at e
    rw [pow_zero,mul_one] at e
    nlinarith
  let j := Nat.find u-1
  have b : x*3^j ≤ n := not_lt.mp (Nat.find_min u (by unfold j;omega))
  have a := Nat.find_spec u
  unfold P at a
  rw [←Nat.sub_add_cancel r,pow_succ',←mul_assoc,Nat.mul_comm x 3] at a
  have r : T^3 ≤ 3^j := by
    have d := (c.scale.trans_lt a).trans_le (Nat.mul_le_mul_right _ c.room)
    rw [show (10:ℕ)=7+3 by decide,pow_add] at d
    exact (Nat.lt_of_mul_lt_mul_left d).le
  have d : T^21*3^197 ≤ (T^2*3^(11*S+251)*3^j)^2 :=
    c.square.trans (Nat.pow_le_pow_left (a.le.trans (Nat.mul_le_mul_right _ c.short)) _)
  rw [show (21:ℕ)=4+17 by decide,pow_add T, Nat.mul_assoc (T^4),
    Nat.mul_assoc (T^2),←pow_add 3,mul_pow,←pow_mul T] at d
  have m := (Nat.mul_le_mul_right (3^197) (Nat.pow_le_pow_left c.many 17)).trans
    (Nat.le_of_mul_le_mul_left d (Nat.pow_pos pos))
  rw [←pow_mul,←pow_add,←pow_mul] at m
  have z := (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp m
  have w := minimum_width S
  refine ⟨j,b,a,?_,by omega,by omega,?_⟩
  · have h0 : 0 < n := lt_of_lt_of_le (Nat.pow_pos pos) c.scale
    apply Nat.le_of_mul_le_mul_left _ h0
    rw [←pow_succ']
    have bound := Nat.pow_le_pow_left (a.le.trans (Nat.mul_le_mul_right _ c.short)) 5
    rw [Nat.mul_assoc (T^2),←pow_add,Nat.add_comm _ j,mul_pow,←pow_mul,←pow_mul,
      Nat.mul_comm (j+(11*S+251)) 5] at bound
    exact bound.trans (Nat.mul_le_mul_right _ c.scale)
  calc
    _ ≤ (T^2*3^(11*S+251)*3^j)^4*T := Nat.mul_le_mul_right T (Nat.pow_le_pow_left
      (a.le.trans (Nat.mul_le_mul_right _ c.short)) _)
    _ = T^9*3^(4*(j+(11*S+251))) := by
      rw [Nat.mul_assoc (T^2),←pow_add,Nat.add_comm _ j,Nat.mul_comm 4,pow_mul,mul_pow,←pow_mul]
      rw [Nat.mul_right_comm, ←pow_succ]
    _ ≤ _ := Nat.le_refl _

def price (S i : ℕ) := 4*capital S*(i+1)^4

theorem price_pos (S i : ℕ) : 0<price S i :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos (by omega))

theorem capital_le (S i : ℕ) : capital S≤price S i :=
  (Nat.le_mul_of_pos_left _ (by decide : 0<4)).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))

structure SizedTrack (S i n B H : ℕ) : Prop extends Reach S B H where
  lower : price S i*3^B≤n
  upper : n<3*price S i*3^B
  scale : n^4≤3^(5*(B+(11*S+251)))

theorem choose_track (a : 24≤S) (h : RoomFor S (price S i) n T) :
    ∃ B H, SizedTrack S i n B H ∧ n^4*T≤T^9*3^(4*(B+(11*S+251))) := by
  obtain ⟨B,l,r,u,w,q,y⟩ := bucket a (price_pos _ _) h
  obtain ⟨H,q⟩ := reach a w q
  exact ⟨B,H,⟨q,l,r,u⟩,y⟩

end
end Barrier.Lift.Growth
