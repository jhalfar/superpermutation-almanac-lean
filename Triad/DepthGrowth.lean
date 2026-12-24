-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.Room

/-! Keep the remainders between levels. The total width determines the next level up to a single final division. -/
namespace Barrier.Lift.Growth
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring _root_.Barrier.Lift.Layout
open scoped Classical
set_option synthInstance.maxSize 4096
variable {S H n j i k l h g t B : ℕ} {b d m : Width} {K : Arity} {c : Config}

def accumulated (S : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => accumulated S k+(S+accumulated S k/26)

def depths (S : ℕ) : Width
  | 0 => 0
  | k+1 => S+accumulated S k/26

def total (m : Width) (h : ℕ) := ∑ i∈Icc 1 h, m i

@[simp] theorem total_zero (m : Width) : total m 0=0 := by simp [total]

theorem total_succ (m : Width) (h : ℕ) : total m (h+1)=total m h+m (h+1) :=
  sum_Icc_succ_top (by omega) m

theorem total_mono (m : Width) : Monotone (total m) := by
  apply monotone_nat_of_le_succ
  intro i;rw [total_succ];omega

theorem term_le (m : Width) (h : ℕ) : m (h+1)≤total m (h+1) := by rw [total_succ];omega

theorem total_paid (S h : ℕ) : total (depths S) h=accumulated S h := by
  induction h
  · rw [total_zero,accumulated]
  rename_i h ih
  rw [total_succ,ih,accumulated,depths]

theorem geom (S h : ℕ) :
    26*depths S (h+1) ≤ total (depths S) h+26*S ∧
      total (depths S) h+26*S ≤ 26*depths S (h+1)+25 := by
  rw [total_paid,depths]
  omega

theorem step (S : ℕ) (p : 1≤j) :
    depths S j+depths S j/26 ≤ depths S (j+1) ∧
      depths S (j+1) ≤ depths S j+(depths S j+25)/26 := by
  have a := geom S (j-1)
  have b := geom S j
  have c := total_succ (depths S) (j-1)
  rw [Nat.sub_add_cancel p] at a c
  omega

theorem depths_mono (S : ℕ) : Monotone (depths S) := by
  apply monotone_nat_of_le_succ
  rintro (_|i)
  · exact Nat.zero_le _
  have := step S (by omega : 1 ≤ i+1)
  omega

theorem initial (u : 1≤h) : S≤depths S h := by
  have t := depths_mono S u
  rw [depths, accumulated] at t
  omega

theorem initial_step (S : ℕ) (j : ℕ) : depths S (j+1)≤2*max S (depths S j) := by
  by_cases e : j=0
  · rw [e]
    change S+0/26≤2*max S 0
    omega
  have := step S (show 1≤j by omega)
  omega

-- Each previous linear bound gives a valid time to pass to the next slope.
namespace Tangents

variable {S : ℕ} {f : ℕ → ℕ}

def line (S : ℕ) (f : ℕ → ℕ) (r c : ℕ) :=
  ∀ {h : ℕ}, 1≤h → S+r*(h-1)≤f h+c

theorem advance {r c v d m : ℕ}
    (a : 624≤S) (initial : S≤f 1)
    (step : ∀ {h}, 1≤h → f h+f h/26≤f (h+1))
    (old : line S f r c) (_mon : r≤v)
    (cross : 26*v+c ≤ 624+r*m) (offset : c+(v-r)*m ≤ d) : line S f v d := by
  intro h u
  induction h,u using Nat.le_induction
  · simp only [Nat.sub_self,Nat.mul_zero,Nat.add_zero]
    omega
  rename_i h p ih
  have grow := step p
  have age : h=(h-1)+1 := (Nat.sub_add_cancel p).symm
  have now : S+v*(h+1-1) = S+v*(h-1)+v := by
    rw [Nat.add_sub_cancel]
    conv_lhs => rw [age, Nat.mul_add, Nat.mul_one, ←Nat.add_assoc]
  by_cases big : 26*v≤f h
  · have delta : v≤f h/26 := by omega
    omega
  have o := old p
  have low : h ≤ m := by
    by_contra! hgt
    have := Nat.mul_le_mul_left r (by omega : m≤h-1)
    omega
  have fresh := old (by omega : 1≤h+1)
  have := Nat.mul_le_mul_left (v-r) low
  rw [Nat.sub_mul] at this
  rw [Nat.add_sub_cancel] at fresh ⊢
  omega


set_option maxHeartbeats 1500000 in
theorem envelope (a : 624≤S) (b : S≤f 1)
    (g : ∀ {h}, 1≤h → f h+f h/26≤f (h+1))
    (h24 : line S f 24 0) :
    line S f 26 5 ∧ line S f 52 355 ∧ line S f 78 1064 := by
  have h25 : line S f 25 2 := advance (m:=2) a b g h24 (by decide) (by decide) (by decide)
  have h26 : line S f 26 5 := advance (m:=3) a b g h25 (by decide) (by decide) (by decide)
  have h27 : line S f 27 9 := advance (m:=4) a b g h26 (by decide) (by decide) (by decide)
  have h28 : line S f 28 14 := advance (m:=5) a b g h27 (by decide) (by decide) (by decide)
  have h29 : line S f 29 20 := advance (m:=6) a b g h28 (by decide) (by decide) (by decide)
  have h30 : line S f 30 27 := advance (m:=7) a b g h29 (by decide) (by decide) (by decide)
  have h31 : line S f 31 34 := advance (m:=7) a b g h30 (by decide) (by decide) (by decide)
  have h32 : line S f 32 42 := advance (m:=8) a b g h31 (by decide) (by decide) (by decide)
  have h33 : line S f 33 51 := advance (m:=9) a b g h32 (by decide) (by decide) (by decide)
  have h34 : line S f 34 61 := advance (m:=10) a b g h33 (by decide) (by decide) (by decide)
  have h35 : line S f 35 72 := advance (m:=11) a b g h34 (by decide) (by decide) (by decide)
  have h36 : line S f 36 83 := advance (m:=11) a b g h35 (by decide) (by decide) (by decide)
  have h37 : line S f 37 95 := advance (m:=12) a b g h36 (by decide) (by decide) (by decide)
  have h38 : line S f 38 108 := advance (m:=13) a b g h37 (by decide) (by decide) (by decide)
  have h39 : line S f 39 122 := advance (m:=14) a b g h38 (by decide) (by decide) (by decide)
  have h40 : line S f 40 136 := advance (m:=14) a b g h39 (by decide) (by decide) (by decide)
  have h41 : line S f 41 151 := advance (m:=15) a b g h40 (by decide) (by decide) (by decide)
  have h42 : line S f 42 167 := advance (m:=16) a b g h41 (by decide) (by decide) (by decide)
  have h43 : line S f 43 183 := advance (m:=16) a b g h42 (by decide) (by decide) (by decide)
  have h44 : line S f 44 200 := advance (m:=17) a b g h43 (by decide) (by decide) (by decide)
  have h45 : line S f 45 217 := advance (m:=17) a b g h44 (by decide) (by decide) (by decide)
  have h46 : line S f 46 235 := advance (m:=18) a b g h45 (by decide) (by decide) (by decide)
  have h47 : line S f 47 254 := advance (m:=19) a b g h46 (by decide) (by decide) (by decide)
  have h48 : line S f 48 273 := advance (m:=19) a b g h47 (by decide) (by decide) (by decide)
  have h49 : line S f 49 293 := advance (m:=20) a b g h48 (by decide) (by decide) (by decide)
  have h50 : line S f 50 313 := advance (m:=20) a b g h49 (by decide) (by decide) (by decide)
  have h51 : line S f 51 334 := advance (m:=21) a b g h50 (by decide) (by decide) (by decide)
  have h52 : line S f 52 355 := advance (m:=21) a b g h51 (by decide) (by decide) (by decide)
  have h53 : line S f 53 377 := advance (m:=22) a b g h52 (by decide) (by decide) (by decide)
  have h54 : line S f 54 399 := advance (m:=22) a b g h53 (by decide) (by decide) (by decide)
  have h55 : line S f 55 422 := advance (m:=23) a b g h54 (by decide) (by decide) (by decide)
  have h56 : line S f 56 445 := advance (m:=23) a b g h55 (by decide) (by decide) (by decide)
  have h57 : line S f 57 469 := advance (m:=24) a b g h56 (by decide) (by decide) (by decide)
  have h58 : line S f 58 493 := advance (m:=24) a b g h57 (by decide) (by decide) (by decide)
  have h59 : line S f 59 518 := advance (m:=25) a b g h58 (by decide) (by decide) (by decide)
  have h60 : line S f 60 543 := advance (m:=25) a b g h59 (by decide) (by decide) (by decide)
  have h61 : line S f 61 569 := advance (m:=26) a b g h60 (by decide) (by decide) (by decide)
  have h62 : line S f 62 595 := advance (m:=26) a b g h61 (by decide) (by decide) (by decide)
  have h63 : line S f 63 621 := advance (m:=26) a b g h62 (by decide) (by decide) (by decide)
  have h64 : line S f 64 648 := advance (m:=27) a b g h63 (by decide) (by decide) (by decide)
  have h65 : line S f 65 675 := advance (m:=27) a b g h64 (by decide) (by decide) (by decide)
  have h66 : line S f 66 703 := advance (m:=28) a b g h65 (by decide) (by decide) (by decide)
  have h67 : line S f 67 731 := advance (m:=28) a b g h66 (by decide) (by decide) (by decide)
  have h68 : line S f 68 759 := advance (m:=28) a b g h67 (by decide) (by decide) (by decide)
  have h69 : line S f 69 788 := advance (m:=29) a b g h68 (by decide) (by decide) (by decide)
  have h70 : line S f 70 817 := advance (m:=29) a b g h69 (by decide) (by decide) (by decide)
  have h71 : line S f 71 847 := advance (m:=30) a b g h70 (by decide) (by decide) (by decide)
  have h72 : line S f 72 877 := advance (m:=30) a b g h71 (by decide) (by decide) (by decide)
  have h73 : line S f 73 907 := advance (m:=30) a b g h72 (by decide) (by decide) (by decide)
  have h74 : line S f 74 938 := advance (m:=31) a b g h73 (by decide) (by decide) (by decide)
  have h75 : line S f 75 969 := advance (m:=31) a b g h74 (by decide) (by decide) (by decide)
  have h76 : line S f 76 1000 := advance (m:=31) a b g h75 (by decide) (by decide) (by decide)
  have h77 : line S f 77 1032 := advance (m:=32) a b g h76 (by decide) (by decide) (by decide)
  have h78 : line S f 78 1064 := advance (m:=32) a b g h77 (by decide) (by decide) (by decide)
  exact ⟨h26,h52,h78⟩

end Tangents

-- Carry the undistributed digits to the next level before rounding.
def pool (S h : ℕ) := 26*S+accumulated S (h-1)

theorem pool_charge (u : 1≤h) : pool S h/26=depths S h := by
  obtain ⟨j,rfl⟩ : ∃ j, h=j+1 := ⟨h-1,by omega⟩
  rw [pool,Nat.add_sub_cancel,depths]
  omega

theorem pool_step (u : 1≤h) : pool S h+pool S h/26≤pool S (h+1) := by
  obtain ⟨j,rfl⟩ : ∃ j, h=j+1 := ⟨h-1,by omega⟩
  rw [pool_charge u,depths,pool,pool,Nat.add_sub_cancel,Nat.add_sub_cancel,accumulated]
  omega

theorem slopes (a : 24≤S) :
    Tangents.line (26*S) (pool S) 26 5 ∧ Tangents.line (26*S) (pool S) 52 355 ∧
      Tangents.line (26*S) (pool S) 78 1064 := by
  apply Tangents.envelope (S:=26*S) (f:=pool S) (by omega) (by unfold pool;omega) (fun u => pool_step u)
  intro j u
  induction j,u using Nat.le_induction
  · simp only [pool,Nat.sub_self,Nat.mul_zero,accumulated,Nat.add_zero,Nat.le_refl]
  rename_i j p ih
  have n := pool_step (S:=S) p
  omega

theorem depth_linear (a : 24≤S) (u : 1≤h) : S+(h-1)≤depths S h+1 := by
  have t := (slopes a).1 u
  rw [←pool_charge u]
  omega

theorem lower_short (a : 24≤S) (u : 1≤h) : S+2*(h-1)≤depths S h+14 := by
  have t := (slopes a).2.1 u
  rw [←pool_charge u]
  omega

theorem lower_middle (a : 24≤S) (u : 1≤h) : S+2*(h-1)≤depths S h+14 := lower_short a u

theorem lower_after (a : 24≤S) (u : 1≤h) : S+3*(h-1)≤depths S h+41 := by
  have t := (slopes a).2.2 u
  rw [←pool_charge u]
  omega

end
end Barrier.Lift.Growth
