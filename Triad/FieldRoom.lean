-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.Distribute
import Mathlib.Tactic.IntervalCases

/-! Explicit field widths meet every finite sizing requirement,
including overlap at consecutive levels and the clock period. -/
namespace Barrier.Lift.Growth
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring _root_.Barrier.Lift.Layout
open scoped Classical
set_option synthInstance.maxSize 4096
variable {S H n j i k l h g t B : ℕ} {b d m : Width} {K : Arity} {c : Config}

theorem start_lower (a : 24≤S) (B H j : ℕ) :
    22*depths S (j+1) ≤ start (digits S B H) (j+1)+11*S+249 := by
  have t := (geom S j).1
  have init := initial (S:=S) (by omega : 1≤j+1)
  have p := total_lower S B H j
  have z : digits S B H 0=11*(S-24)+80+min 22 (22*(S-24)) := rfl
  rw [full_start,z]
  omega

theorem overlay_room (a : 24≤S) (B H j : ℕ) :
    width j+1≤(upper S j+3)/4 ∧
      packedSpace j (pulseWidth (upper S j)) (width j) ≤ start (digits S B H) (max 1 (j-1)) := by
  by_cases tiny : S=24 ∧ j≤2
  · rcases tiny with ⟨rfl,jl⟩
    rw [show max 1 (j-1)=0+1 by omega,full_start,total_zero,Nat.add_zero,
      show digits 24 B H 0=80 by rfl]
    interval_cases j <;> decide
  by_cases third : S=24 ∧ j=3
  · rcases third with ⟨rfl,rfl⟩
    refine ⟨by decide,?_⟩
    rw [show max 1 (3-1)=1+1 by decide,full_start,show digits 24 B H 0=80 by rfl]
    exact le_trans (by decide : _ ≤ 80+total (depths 24) 1) (Nat.add_le_add_left (total_lower 24 B H 1) _)
  have good : 4*width j < upper S j := by
    have r := upper_big a j
    have e : 4≤j → 37≤upper S j := by
      intro g
      unfold upper paddedWidth
      rw [ite_eq_left g]
      omega
    unfold width
    by_cases v : 4≤j
    · have := e v
      omega
    have b : 33≤upper S j := by unfold upper paddedWidth; split <;> omega
    omega
  suffices q : max 112 (8+13*((upper S j-1)/4)) ≤ start (digits S B H) (max 1 (j-1)) by
    refine ⟨by omega,?_⟩
    unfold packedSpace pulseWidth
    split_ifs <;> omega
  have t : start (digits S B H) (0+1)=11*(S-24)+80+min 22 (22*(S-24)) := by
    rw [full_start,total_zero,Nat.add_zero]
    rfl
  by_cases low : j≤2
  · have x : depths S j ≤ S+S/26 := by
      refine (depths_mono S low).trans ?_
      rw [depths,accumulated,accumulated]
      omega
    rw [show max 1 (j-1)=0+1 by omega,t,upper,paddedWidth,cap,ite_eq_right (by omega : ¬4≤j)]
    omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2≤j)
  rw [show 2+k=k+1+1 by omega,show max 1 (k+1+1-1)=k+1 by omega]
  have h := start_lower a B H k
  have u : 128 ≤ start (digits S B H) (k+1) := by
    rw [full_start]
    have r := total_lower S B H k
    have p := total_mono (depths S) (by omega : 1≤k)
    rw [total_succ,total_zero,depths_one] at p
    have x : digits S B H 0=11*(S-24)+80+min 22 (22*(S-24)) := rfl
    by_cases e : S=24
    · have e2 := total_mono (depths S) (show 2≤k by omega)
      have := initial (S:=S) (by decide : 1≤1+1)
      rw [total_succ,total_succ,total_zero,depths_one] at e2
      omega
    omega
  have units (r : ℕ) : 24*r≤total (depths S) r := by
    induction r with
    | zero => omega
    | succ r ih =>
      have := initial (S:=S) (by omega : 1≤r+1)
      rw [total_succ]
      omega
  have length : 11*(S-24)+80+24*k≤start (digits S B H) (k+1) := by
    rw [full_start,show digits S B H 0=register S from rfl,register]
    have := (units k).trans (total_lower S B H k)
    omega
  have := (step S (by omega : 1≤k+1)).2
  rw [upper_at _ (by omega),paddedWidth,cap]
  have wide : 11*(S-24)+80+min 22 (22*(S-24))+S≤start (digits S B H) (k+1) := by
    rw [full_start,show digits S B H 0=register S from rfl,register]
    have v := (total_mono (depths S) (show 1≤k by omega)).trans (total_lower S B H k)
    rw [total_succ,total_zero,depths_one] at v
    omega
  by_cases r : S=24 <;> split <;> omega

def arity (d : Width) : Arity := fun j => if j=0 then 0 else 3^(d j)-1
def setup (d : Width) (H : ℕ) : Config :=
  ⟨H,arity d H,3^(d H),150,Nat.pow_pos (by decide)⟩

theorem arity_eq (d : Width) (p : 1≤j) : arity d j+1=3^(d j) := by
  have l := Nat.pow_pos (n:=d j) (by decide : 0<3)
  rw [arity,ite_eq_right (by omega : j≠0)]
  omega

theorem dimensions (a : Reach S B H) :
    Sized (arity (digits S B H)) (setup (digits S B H) H) (digits S B H) (upper S) := by
  refine ⟨⟨a.pos,rfl,?_⟩,rfl,rfl,fun _ h _ => arity_eq _ h,rfl,upper_mono _,?_,
    fun j _ => upper_big a.base j,fun j _ => overlay_room a.base B H j, a.tall,?_,?_⟩
  · intro j p _
    have t := digits_big (H:=H) (B:=B) a.base p
    have h := Nat.pow_lt_pow_right (by decide : 1<3) (by omega : 0<digits S B H j)
    rw [pow_zero,←arity_eq _ p] at h
    omega
  · intro j h _
    exact (digits_size _ _ _ _ h).2.trans (cap_upper S j)
  · intro small i il
    rw [show (1:ℕ)=0+1 by rfl,full_start,total_zero,Nat.add_zero,
      show digits S B H 0=register S from rfl,register] at small
    have := a.base
    have eq : S=24 := by omega
    by_cases u : i=0
    · rw [u,arity,ite_eq_left rfl]
      exact Nat.pow_pos (by decide)
    have f : digits S B H i ≤ 24 := by rw [eq]; exact digits_early B H (by omega) il
    exact (Nat.lt_of_succ_le (arity_eq _ (by omega : 1≤ i)).le).trans_le
      (Nat.pow_le_pow_right (by decide) f)
  intro small
  rw [show (2:ℕ)=1+1 by rfl,full_start,
    show digits S B H 0=register S from rfl,register] at small
  have := a.base
  have eq : S=24 := by omega
  subst S
  constructor
  · change 3<H
    by_contra! h
    have u := a.full.trans_le (total_mono (depths 24) (show H+1≤4 by omega))
    rw [total_paid] at u
    have z := a.large
    have : accumulated 24 4=99 := by decide
    omega
  intro i il
  by_cases u : i=0
  · rw [u,arity,ite_eq_left rfl]
    exact Nat.pow_pos (by decide)
  have f : digits 24 B H i ≤ 32 :=
    (digits_size _ _ _ _ (by omega : 1≤ i)).2.trans
      ((by decide : ∀ j<4, cap (depths 24 j)≤32) i (by omega))
  exact (Nat.lt_of_succ_le (arity_eq _ (by omega : 1≤ i)).le).trans_le
    (Nat.pow_le_pow_right (by decide) f)

set_option exponentiation.threshold 4096 in
theorem counter (a : Reach S B H) (scale : n^4≤3^(5*(B+(11*S+251)))) :
    let c := setup (digits S B H) H
    n^2≤c.A^c.k := by
  change n^2≤(3^digits S B H H)^150
  have p := a.ceiling
  have l := (digits_size S B H H a.pos).1
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [←pow_mul,←pow_mul,←pow_mul]
  refine scale.trans ?_
  exact Nat.pow_le_pow_right (by decide) (by omega)

end
end Barrier.Lift.Growth
