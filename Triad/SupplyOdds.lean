-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.Accuracy

/-! The factor (i+1)^4 cancels the pair probability loss on track i. -/
namespace Barrier.Sampling
noncomputable section
open Finset
open scoped Classical
open Triad Lift
variable {g s t : ℕ} {U α : Type}
variable {L D S m n i h : ℕ}
open Timeline.Job
variable {P : Plot U g s t} {z : Box} {u : U} {l : Block s} {c : Color}
  {X : Field g s} {k : ℕ} {r : Rates} {μ : Lottery (Field g s)}

-- When D=46 a common upper bound of one eighth suffices, as 8^27
-- exceeds 3^51. Each further trit of precision tightens the screen.
theorem copy_bound {x y : ℝ} (p : 0≤x) (v : 0≤y)
    (u : x*3^(D+7)≤1) (w : y*3^(screen D)≤1) :
    x+y ≤ 1/8 ∧ (x+y)^27*3^(D+5)≤1 := by
  let k := D-46
  have t : x*3^(k+5)≤1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by unfold k;omega)) p).trans u
  rw [screen,add_comm 2,pow_add] at w
  rw [pow_add] at t
  have f : (x+y)*3^k≤1/8 := by
    change y*(3^k*3^2)≤1 at w
    linarith only [t,w]
  have z : 1 ≤ (3:ℝ)^k := one_le_pow₀ (by norm_num)
  refine ⟨le_trans (le_mul_of_one_le_right (by positivity) z) f,?_⟩
  calc
    _ ≤ (x+y)^27*3^(k*27+51) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by unfold k;omega)) (by positivity)
    _ = ((x+y)*3^k)^27*3^51 := by rw [pow_add,pow_mul,mul_pow,←mul_assoc]
    _ ≤ (1/8:ℝ)^27*3^51 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) f 27) (by positivity)
    _ ≤ 1 := by norm_num

namespace Accuracy
variable (a : Accuracy S L t D) (e : Proportions r L i)
include a e

theorem demand {w : ℕ} (size : 2*(2*L)^2*3 ≤ 3^w) (v : l.level.val < m) :
    (3:ℝ)≤((i:ℝ)+1)^4*3^(w+2*m)*r.pairMass l := by
  rw [Rates.pairMass,←mul_div_assoc,le_div_iff₀ (by positivity)]
  have share := mul_le_mul e.anchors (one_le_pow₀ e.share (n:=2)) (by norm_num)
    (le_trans (by norm_num) e.anchors)
  rw [one_mul] at share
  have q := mass_room (show l.level.val+1≤m by omega) size
  calc
    _ ≤ _ := le_mul_of_one_le_right (by positivity) share
    _ = 2*(2*(L:ℝ))^2*3*3^(2*(l.level.val+1))*
        (((i:ℝ)+1)^4*r.x*r.y^2) := by ring
    _ ≤ 3^(w+2*m)*(((i:ℝ)+1)^4*r.x*r.y^2) :=
      mul_le_mul_of_nonneg_right q (by have := r.stop;positivity)
    _ = _ := by ring

theorem no_qualifier (k : ℕ) (u : S-15≤m) (v : l.level.val < m) :
    (1-(r.cell s (k+3)).prob (Qualifies l))^((i+1)^4*3^((2*S+63)+2*m))*(t*3^(D+7))≤1 := by
  obtain ⟨w,fit,size,major⟩ := a.enough
  let n := (i+1)^4*3^(w+2*m)
  let p := (r.cell s (k+3)).prob (Qualifies l)
  have b := a.demand e size v
  have c : (3:ℝ)≤(n:ℝ)*p := by
    simp only [n,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    exact b.trans (mul_le_mul_of_nonneg_left (r.qualifies_lower _ _) (by positivity))
  exact grouped (Lottery.prob_pos _ _) (Lottery.prob_le _ _) c fit major
    (no_hit_bound (Lottery.prob_pos _ _) (Lottery.prob_le _ _))

theorem failure (b : IID (r.cell s (k+3)) μ) (u0 : S-15≤m) (v : l.level.val < m)
    (w : ∀ j, (batch P z u l j).card=(i+1)^4*3^((2*S+63)+2*m)) (c : Color) :
    μ.prob (fun x => ¬struck P z u l c x)≤1/3^D := by
  have o := a.no_qualifier e k u0 v
  have q := a.small_mask e
  have f := a.tiny (opp c)
  let p := (1-(r.cell s (k+3)).prob (Qualifies l))^((i+1)^4*3^((2*S+63)+2*m))
  have p0 : 0≤p := pow_nonneg (sub_nonneg.mpr (Lottery.prob_le _ _)) _
  have j := r.outside
  have b0 := copy_bound (D:=D) (x:=(t:ℝ)*p) (y:=Cylinder.width (t/27)*(3*r.z))
    (by positivity) (by positivity) (by rw [mul_comm (t:ℝ),mul_assoc];exact o) q
  obtain ⟨first,last⟩ := b0
  have h := b.test_bound (P:=P) (z:=z) (u:=u) (l:=l) a.multiple c
    (p:=(1-(r.cell s (k+3)).prob (Qualifies l))^((i+1)^4*3^((2*S+63)+2*m)))
    (pow_nonneg (sub_nonneg.mpr (Lottery.prob_le _ _)) _) (fun j => by rw [w j]) first
  apply h.trans
  rw [le_div_iff₀ (by positivity)]
  rw [pow_add (3:ℝ) D 7] at o
  rw [pow_add (3:ℝ) D 5] at f last
  unfold p at last
  linarith only [o,f,last]

end Accuracy
end
end Barrier.Sampling
