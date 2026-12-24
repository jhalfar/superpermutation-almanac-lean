-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.TrackScale

/-! Verify the single-track sizes simultaneously, including the
last and thinnest track. -/
namespace Barrier.Lift.Growth
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring _root_.Barrier.Lift.Layout
open scoped Classical
set_option synthInstance.maxSize 4096
open Sampling
set_option exponentiation.threshold 8000
variable {n i j g S L A T D t M : ℕ} {q : ℝ}

theorem population_root {T n D A K s : ℕ} (p : 0<T)
    (b : T^21*3^7 ≤ n^2*(3^s*K^2)) (r : n≤D*A) (h : D^2*3^s ≤ 3^7*T^3) :
    T^9 ≤ A*K := by
  have x : T^21*3^7 ≤ D^2*3^s*(A*K)^2 := by
    refine (b.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left r 2))).trans ?_
    rw [mul_pow,mul_pow]
    exact le_of_eq (by ring)
  have c := x.trans (Nat.mul_le_mul_right _ h)
  rw [Nat.mul_comm (T^21),Nat.mul_assoc (3^7) (T^3)] at c
  have d := Nat.le_of_mul_le_mul_left c (by decide : 0<3^7)
  rw [show (21:ℕ)=3+9*2 by decide,pow_add,pow_mul T 9] at d
  exact (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp (Nat.le_of_mul_le_mul_left d (Nat.pow_pos p))

namespace WindowSize
variable (w : WindowSize S L n T)
include w

theorem count : T≤n := (Nat.le_self_pow (by decide : 10≠0) T).trans w.lower
theorem size : 2≤n := w.two.trans w.count
theorem space : spent n L T<n := enough_anchors w.dilute w.size _ w.height
theorem degree {j : ℕ} (u : j≤10) : T^j≤n :=
  (Nat.pow_le_pow_right (lt_of_lt_of_le (by decide : 0<2) w.two) u).trans w.lower

theorem starter (a : 24≤S) : 3072*capital S ≤ T^5 := by
  calc
    _ ≤ 3^8*3^(extra S) := Nat.mul_le_mul_right _ (by decide)
    _ = 3^(8+extra S) := by rw [pow_add]
    _ ≤ (3^(14*(S-24)+105+240*min (S-24) 1))^5 := by rw [←pow_mul];exact Nat.pow_le_pow_right (by decide) (by unfold extra;omega)
    _ ≤ _ := Nat.pow_le_pow_left w.room _

theorem broad : 1000000≤T := by
  refine le_trans ?_ w.room
  exact (by decide : 1000000≤3^105).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem paid (a : 24≤S) : RoomFor S (price S (charge n i)) n T := by
  have v := Nat.pow_le_pow_left (charge_sq w.height w.two i) 2
  have u : 3*price S (charge n i)≤T^7 := by
    calc
      _ = 12*capital S*((charge n i+1)^2)^2 := by unfold price; ring
      _ ≤ 12*capital S*(16*T)^2 := Nat.mul_le_mul_left _ v
      _ = (3072*capital S)*T^2 := by ring
      _ ≤ T^5*T^2 := Nat.mul_le_mul_right _ (w.starter a)
      _ = _ := (pow_add _ 5 2).symm
  have d : 3*price S (charge n i) ≤ T^2*3^(11*S+251) := by
    have z := Nat.pow_le_pow_left (charge_sharp w.height w.broad i) 2
    have f : 12*((charge n i+1)^2)^2 ≤ 9*T^2 := by
      rw [mul_pow,mul_pow] at z
      omega
    calc
      _ = 12*((charge n i+1)^2)^2*capital S := by unfold price; ring
      _ ≤ 9*T^2*capital S := Nat.mul_le_mul_right _ f
      _ = T^2*(3^2*3^(extra S)) := by unfold capital; ring
      _ = _ := by rw [←pow_add,show 2+extra S=11*S+251 by unfold extra;omega]
  exact ⟨u,w.lower,w.square,d,w.room⟩

theorem fraction (e : i<T) : 4*divisor L i^2≤n := by
  have v := Nat.mul_le_mul w.small (Nat.pow_le_pow_left e 2)
  have h : divisor L i≤T^3 := by rwa [pow_succ' T 2]
  have q := Nat.mul_le_mul (Nat.pow_le_pow_left w.two 2) (Nat.pow_le_pow_left h 2)
  rw [←pow_mul,←pow_add] at q
  exact q.trans (w.degree (by decide))

theorem strip (e : i<T) : Shares L (charge n i) (n-spent n L T) (amount n L i) n := by
  have p : 0<divisor L (charge n i) := by
    have h := w.dilute
    unfold divisor;exact Nat.mul_pos (by omega) (by positivity)
  have b := charge_sharp w.height w.broad i
  have c := Nat.le_self_pow (by decide : 2≠0) (charge n i+1)
  have v := w.fraction (i:=charge n i) (by omega)
  have y := resident_square p v w.size
  have t := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp ((w.degree (by decide)).trans y)
  refine ⟨reserve_le w.dilute _ _ w.height,?_,spend_share p v,lt_of_lt_of_le
    ((by decide : 0<2).trans_le w.two) t,y,w.single _ t⟩
  rw [Nat.sub_sub_self w.space.le]
  exact spent_le _ _ _ w.height

theorem population_size (e : i<T) : T^9 ≤ amount n L i*premium := by
  have pos : 0<T := lt_of_lt_of_le (by decide : 0<2) w.two
  have h : (2*L*(charge n i+1)^2)^2*3^2 ≤ 3^7*T^3 := by
    calc
      _ ≤ (2*L*(16*T))^2*3^2 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (charge_sq w.height w.two i)) _)
      _ = (32*L)^2*3^2*T^2 := by ring
      _ ≤ 3^7*T*T^2 := Nat.mul_le_mul_right _ w.diluted
      _ = _ := by ring
  apply population_root pos _ (w.strip e).resident h
  exact ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<3) (by decide : 7≤197))).trans w.square).trans
    (Nat.le_mul_of_pos_right _ (by decide : 0<3^2*premium^2))

end WindowSize
end
end Barrier.Lift.Growth
