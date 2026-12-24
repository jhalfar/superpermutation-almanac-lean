-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.Reach

/-! Distribute the excess one field at a time. The extra field
uses a constant depending only on the initial depth. -/
namespace Barrier.Lift.Growth
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring _root_.Barrier.Lift.Layout
open scoped Classical
set_option synthInstance.maxSize 4096
variable {S H n j i k l h g t B : ℕ} {b d m : Width} {K : Arity} {c : Config}

def extra (S : ℕ) := 11*S+249

-- The register only stores overlays. The track allocation also pays for the tape.
def register (S : ℕ) := 11*(S-24)+80+min 22 (22*(S-24))

def cap (m : ℕ) := m+m/10+1

def paddedWidth (h x : ℕ) := max (cap x) (max (h+32) (if 4≤h then 37 else 33))

def upper (S : ℕ) : Width := fun j => paddedWidth j (max S (depths S j))

theorem slack_step (S h : ℕ) :
    slack S h ≤ slack S (h+1) ∧
    slack S (h+1) ≤ slack S h + depths S (h+1)/10+1 := by
  by_cases small : S=24 ∧ h<10
  · rw [small.1]
    have e : ∀ j<10, slack 24 j ≤ slack 24 (j+1) ∧
        slack 24 (j+1) ≤ slack 24 j + depths 24 (j+1)/10+1 := by decide
    exact e h small.2
  rw [slack,ite_eq_right small,slack,ite_eq_right (by omega),←total_paid,←total_paid,total_succ]
  omega

@[simp] theorem slack_zero (S : ℕ) : slack S 0=0 := by
  simp [slack,delayed,accumulated]

def fillDigits (S w : ℕ) : Width := fun j =>
  if j=0 then register S else depths S j+(min (slack S j) w-min (slack S (j-1)) w)

def digits (S B H : ℕ) := fillDigits S (B-total (depths S) H)

theorem fill_eq (S w h : ℕ) :
    total (fillDigits S w) h=total (depths S) h+min (slack S h) w := by
  induction h
  · simp
  · rename_i h ih
    have := slack_step S h
    rw [total_succ,ih,fillDigits,total_succ,ite_eq_right (Nat.succ_ne_zero h),Nat.add_sub_cancel]
    omega

theorem digits_total (a : Reach S B H) : total (digits S B H) H=B := by
  have := a.room
  have := a.spare
  rw [digits,fill_eq]
  omega

theorem digits_volume (a : Reach S B H) : volume (digits S B H) H=3^B := by
  rw [volume_eq,←total,digits_total a]

theorem digits_size (S B H h : ℕ) (p : 1 ≤ h) :
    depths S h ≤ digits S B H h ∧ digits S B H h ≤ cap (depths S h) := by
  rw [digits,fillDigits,ite_eq_right (by omega : h≠0)]
  have e := slack_step S (h-1)
  rw [Nat.sub_add_cancel p] at e
  unfold cap
  omega

theorem digits_early (B H : ℕ) {i : ℕ} (a : 1≤ i) (v : i≤2) : digits 24 B H i≤24 := by
  have t : slack 24 i=0 ∧ depths 24 i≤24 :=
    (by decide : ∀ j<3, slack 24 j=0 ∧ depths 24 j≤24) i (by omega)
  rw [digits,fillDigits,ite_eq_right (by omega : i≠0),t.1]
  omega

theorem digits_big (a : 24 ≤ S) (p : 1 ≤ h) : h+2 ≤ digits S B H h := by
  have l := depth_linear a p
  have t := (digits_size S B H h p).1
  omega

theorem upper_mono (S : ℕ) : Monotone (upper S) := by
  intro i j e
  have l := depths_mono S e
  unfold upper paddedWidth cap
  split_ifs <;> omega

theorem upper_at (S : ℕ) (p : 1 ≤ h) : upper S h=paddedWidth h (depths S h) := by
  rw [upper,max_eq_right (initial p)]

theorem upper_big (_a : 24 ≤ S) (j : ℕ) : j+32 ≤ upper S j := by
  unfold upper paddedWidth
  omega

theorem cap_upper (S h : ℕ) : cap (depths S h) ≤ upper S h := by
  unfold upper paddedWidth cap
  omega

theorem total_lower (S B H j : ℕ) : total (depths S) j ≤ total (digits S B H) j := by
  rw [digits,fill_eq]
  omega

theorem full_start (d : Width) (h : ℕ) : start d (h+1)=d 0+total d h := by
  induction h
  · rw [start,start,total_zero];omega
  · rename_i k ih
    rw [start,ih,total_succ,Nat.add_assoc]

end
end Barrier.Lift.Growth
