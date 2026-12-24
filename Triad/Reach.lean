-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.DepthGrowth

/-! Choose the height for a given total width, before deciding how
to distribute that width between individual levels. -/
namespace Barrier.Lift.Growth
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring _root_.Barrier.Lift.Layout
open scoped Classical
set_option synthInstance.maxSize 4096
variable {S H n j i k l h g t B : ℕ} {b d m : Width} {K : Arity} {c : Config}

@[simp] theorem depths_one (S : ℕ) : depths S 1 = S := by simp [depths, accumulated]

-- Reserve the first two fields for the narrow register. By the tenth
-- level the later fields can take the entire usual share.
def delayed : ℕ → ℕ
  | 0 | 1 | 2 => 0
  | 3 => 3
  | 4 => 6
  | 5 => 9
  | 6 => 12
  | 7 => 15
  | 8 => 19
  | 9 => 23
  | _ => 0

def slack (S h : ℕ) :=
  if S=24 ∧ h<10 then delayed h else accumulated S h/10

theorem slack_upper (S h : ℕ) : slack S h ≤ accumulated S h/10+1 := by
  unfold slack
  split
  · rename_i w
    rw [w.1]
    exact (by decide : ∀ i<10, delayed i ≤ accumulated 24 i/10+1) h w.2
  omega

structure Reach (S B H : ℕ) : Prop where
  base : 24≤S
  high : 2≤H
  large : 16*S+92≤B
  far : S=24 ∨ 100*S≤B
  room : total (depths S) H≤B
  full : B<total (depths S) (H+1)

theorem reach (a : 24≤S) (w : 16*S+92≤B) (y : S=24 ∨ 100*S≤B) : ∃ H, Reach S B H := by
  let P j := B<total (depths S) j
  have e : ∃ j, P j := by
    refine ⟨B+1,?_⟩
    have u := depth_linear (h:=B+1) a (by omega)
    have r := term_le (depths S) B
    unfold P;omega
  have l : 2<Nat.find e := by
    have z := Nat.find_spec e
    unfold P at z
    by_contra p
    have t := total_mono (depths S) (not_lt.mp p)
    have r : total (depths S) 2≤3*S := by
      rw [total_succ,total_succ,total_zero]
      have lo := (step S (by decide : 1≤1)).2
      rw [depths_one] at lo ⊢
      omega
    omega
  refine ⟨Nat.find e-1,a,by omega,w,y,?_,?_⟩
  · exact not_lt.mp (Nat.find_min e (by omega))
  rw [Nat.sub_add_cancel (by omega)]
  exact Nat.find_spec e

namespace Reach
variable (a : Reach S B H)
include a

theorem pos : 1≤H := le_trans (by decide) a.high

theorem tall : 3≤H := by
  by_contra! h
  have t := total_mono (depths S) (by omega : H+1≤3)
  have x := (step S (by decide : 1≤1)).2
  have y := (step S (by decide : 1≤2)).2
  have z : total (depths S) 3 ≤ 6*S+3 := by
    rw [total_succ,total_succ,total_succ,total_zero]
    simp only [Nat.reduceAdd,depths_one] at x y ⊢
    omega
  have := a.full
  have := a.large
  have := a.base
  omega

theorem floor : depths S H + S ≤ B := by
  have lo : S ≤ total (depths S) (H-1) := by
    have h := a.high
    have t := total_mono (depths S) (by omega : 1 ≤ H-1)
    rw [total_succ,total_zero,zero_add,depths_one] at t
    exact t
  have r := a.room
  have v := total_succ (depths S) (H-1)
  rw [Nat.sub_add_cancel a.pos] at v
  omega

theorem ceiling : B+11*S+251≤60*depths S H := by
  have l := (geom S H).2
  have u := (step S a.pos).2
  have j := a.base
  have z := initial (S:=S) a.pos
  have t := a.full
  rw [total_succ] at t
  omega

theorem ceiling_plus : 26*B+676*S≤729*depths S H+675 := by
  have l := (geom S (H-1)).2
  have r := total_succ (depths S) (H-1)
  rw [Nat.sub_add_cancel a.pos] at l r
  have u := (step S a.pos).2
  have j := a.base
  have t := a.full
  have z := initial (S:=S) a.pos
  rw [total_succ] at t
  omega

theorem floorFat : depths S H + S + 245 ≤ B := by
  have b := a.large
  have u := a.base
  have r := a.room
  have e := (geom S (H-1)).1
  have v := total_succ (depths S) (H-1)
  rw [Nat.sub_add_cancel a.pos] at v e
  omega

theorem spare : B ≤ total (depths S) H+slack S H := by
  have t := (geom S H).1
  have r := a.full
  rw [total_succ] at r
  have u := a.large
  have y := a.far
  have j := a.base
  have hi : 10≤H := by
    by_cases small : S=24
    · subst S
      by_contra! h
      have l := total_mono (depths 24) (show H+1≤10 by omega)
      have e : total (depths 24) 10=279 := by rw [total_paid]; decide
      have := a.full
      omega
    by_contra! h
    have m : total (depths S) (H+1) ≤ 2*S*(H+1) := by
      have control : ∀ i≤10, total (depths S) i ≤ 2*S*i := by
        intro i l
        induction i with
        | zero => simp
        | succ i ih =>
          have u := ih (by omega)
          have v := Nat.mul_le_mul_left (2*S) (show i≤9 by omega)
          have e := (geom S i).1
          rw [total_succ,Nat.mul_succ]
          omega
      exact control _ (by omega)
    have u := Nat.mul_le_mul_left (2*S) (show H+1≤10 by omega)
    have := a.full
    omega
  rw [slack,ite_eq_right (by omega),←total_paid]
  omega

end Reach
end
end Barrier.Lift.Growth
