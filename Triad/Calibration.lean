import Triad.Currency

-- The first twenty-five heights keep only tests required by the local union bound.
namespace Barrier.Lift.Growth

namespace Calibrate

def initialBand : ℕ → ℕ
  | 0 => 0
  | 1 => 9
  | 2 => 15
  | 3 => 22
  | 4 => 29
  | 5 => 36
  | 6 => 44
  | 7 => 52
  | 8 => 60
  | 9 => 68
  | 10 => 77
  | 11 => 86
  | 12 => 95
  | 13 => 104
  | 14 => 114
  | 15 => 124
  | 16 => 135
  | 17 => 146
  | 18 => 157
  | 19 => 169
  | 20 => 181
  | 21 => 193
  | 22 => 206
  | 23 => 219
  | 24 => 233
  | 25 => 247
  | _ => 0

def ordinary (s h t : ℕ) := s-15+(t+9*(h-1))/4

def expense (s h x : ℕ) := Layout.Compact.volume h (paddedWidth h x)+Layout.Compact.trialWidth (paddedWidth h x)+3*(s-15)+353
def budget (s h x : ℕ) := 26*x-(15*s+h+1)+250+accumulated s (h-1)%26+Layout.refund h
def fin (s h x : ℕ) := (budget s h x-expense s h x)/2

def cut (s h : ℕ) := if s=24 ∧ h<26 then initialBand h
  else ordinary s h (accumulated s (h-1))

variable {s h x b t z t0 : ℕ}

theorem upper_increment (a : 24≤s) (p : 1≤h) (u : h≠4) :
    upper s h+2 ≤ upper s (h+1+1) := by
  have v := (step s p).1
  have w := (step s (show 1≤h+1 by omega)).1
  have m := initial (S:=s) p
  rw [upper_at _ p,upper_at _ (show 1≤h+1+1 by omega)]
  unfold paddedWidth cap
  split_ifs <;> omega

theorem upper_charged (a : 24≤s) (p : 1≤h) : Layout.Compact.Charged (upper s) h := by
  unfold Layout.Compact.Charged Layout.Compact.prior Layout.Compact.rebate
  have u := upper_big a h
  have v := upper_mono s (Nat.sub_le h 1)
  by_cases q : h≤2
  · split_ifs <;> omega
  by_cases six : h=6
  · subst h
    have l := (step s (by decide : 1≤5)).1
    rw [show (5:ℕ)+1=6 by rfl] at l
    have b : upper s (6-1)+1 ≤ upper s 6 := by
      rw [upper_at _ (by decide),upper_at _ (by decide)]
      unfold paddedWidth cap
      norm_num
      omega
    have t := upper_mono s (show 6-2≤6-1 by decide)
    split_ifs <;> omega
  have w := upper_increment a (show 1≤h-2 by omega) (by omega)
  rw [show h-2+1+1=h by omega] at w
  by_cases z : h=3
  · subst h
    have l := (step s (by decide : 1≤2)).1
    rw [show (2:ℕ)+1=3 by rfl] at l
    have b : upper s (3-1)+1 ≤ upper s 3 := by
      rw [upper_at _ (by decide),upper_at _ (by decide)]
      unfold paddedWidth cap
      norm_num
      omega
    split_ifs <;> omega
  split_ifs <;> omega

theorem box_bound (a : 24≤s) (p : 1≤h) (low : s+(h-1)≤x+1) :
    10*paddedWidth h x≤11*x+100 := by
  unfold paddedWidth cap
  split <;> omega

set_option maxHeartbeats 1500000 in
theorem initial_ok : ∀ h<26,
    initialBand h ≤ ordinary 24 h (accumulated 24 (h-1)) ∧
    (1≤h → 9 ≤ initialBand h ∧
    10*(paddedWidth h (depths 24 h)+h+4+Layout.Compact.volume h (paddedWidth h (depths 24 h))+initialBand h+96)≤
      459*(initialBand h-initialBand (h-1))) := by
  decide

theorem cut_le : cut s h ≤ ordinary s h (accumulated s (h-1)) := by
  unfold cut
  split
  · rename_i p
    rw [p.1]
    exact (initial_ok _ p.2).1
  exact le_rfl

set_option maxHeartbeats 4900000 in
theorem initial_plain : ∀ k<13, ∀ j<11,
    let s:=24+k
    let h:=1+j
    let t:=accumulated s (h-1)
    let x:=s+t/26
    expense s h x + 2*cut s h ≤ budget s h x := by decide

set_option maxHeartbeats 650000 in
theorem plain (a : 24≤s) (p : 1≤h)
    (low : s+(h-1)≤x+1) (w : t+26*s≤26*x+t%26) (eq : t=accumulated s (h-1))
    (depth : x=s+t/26) :
    expense s h x + 2*cut s h ≤ budget s h x := by
  by_cases near : s≤36 ∧ 1≤h ∧ h≤11
  · have r := initial_plain (s-24) (by omega) (h-1) (by omega)
    dsimp only at r
    rw [Nat.add_sub_of_le a,Nat.add_sub_of_le near.2.1,←eq,←depth] at r
    exact r
  have cuts : cut s h ≤ ordinary s h t := by rw [eq]; exact cut_le
  have tw := Layout.Compact.trial_le (paddedWidth h x)
  have tr : 6*Layout.Compact.trialWidth (paddedWidth h x) ≤ paddedWidth h x := by omega
  have cv : 10*paddedWidth h x≤11*x+100 := box_bound a p low
  have g : 16*(h/16) ≤ h := Nat.mul_div_le _ _
  have rd : Layout.Compact.rebate h≤35 := by
    unfold Layout.Compact.rebate
    split_ifs <;> decide
  have z : Layout.Compact.volume h (paddedWidth h x)+Layout.Compact.rebate h = 2*paddedWidth h x+6*(h/16)+69 := by
    unfold Layout.Compact.volume
    omega
  have o : 4*ordinary s h t+69 ≤ 4*s+t+9*h := by unfold ordinary;omega
  have ex : expense s h x+45=Layout.Compact.volume h (paddedWidth h x)+
      Layout.Compact.trialWidth (paddedWidth h x)+3*s+353 := by unfold expense;omega
  have b : 26*x+249+t%26 ≤ budget s h x+15*s+h := by unfold budget;rw [←eq];omega
  have lo : s+h ≤ x+2 := by omega
  have mm := Nat.zero_le (t%26)
  clear tw depth eq low
  have r : 9 ≤ Layout.Compact.rebate h := by unfold Layout.Compact.rebate; split_ifs <;> decide
  by_cases k : h≤11
  · have y : 37≤s := by omega
    linarith
  have y : 12≤h := by omega
  linarith

theorem bounds (a : 24≤s) (p : 1≤h) :
    s-15 ≤ cut s h ∧ cut s h ≤ fin s h (depths s h) ∧ fin s h (depths s h) ≤ 16*depths s h ∧
    expense s h (depths s h)+2*fin s h (depths s h) ≤ budget s h (depths s h) := by
  have t := depth_linear a p
  have r : depths s h = s+accumulated s (h-1)/26 := by
    conv => lhs;rw [←Nat.sub_add_cancel p,depths]
  have d := Nat.mod_add_div (accumulated s (h-1)) 26
  have w := plain a p t (t:=accumulated s (h-1)) (by omega) rfl r
  have y := cut_le (s:=s) (h:=h)
  refine ⟨?_,?_⟩
  · unfold cut
    split
    · rename_i c
      rw [c.1]
      exact ((initial_ok _ c.2).2 p).1
    unfold ordinary
    omega
  unfold fin
  have e : budget s h (depths s h)≤32*depths s h := by unfold budget Layout.refund;split <;> omega
  omega

theorem routine (a : 24≤s) (p : 2≤h) (v : s+3*(h-1)≤x+41)
    (low : s+(h-1)≤x+1) (w : t+26*s≤26*x+25) (prev : x≤z+(z+25)/26)
    (inf : t=t0+z) (v2 : s+2*(h-1)≤x+14) :
    10*(3*paddedWidth h x+h+6*(h/16)+73+ordinary s h t+96)≤459*(ordinary s h t-ordinary s (h-1) t0)+10*Layout.Compact.rebate h := by
  have cz : 26*x ≤ 27*z+25 := by omega
  have lc : 10*paddedWidth h x ≤ 11*x+10 ∨ paddedWidth h x≤h+32 ∨ paddedWidth h x≤37 := by
    unfold paddedWidth cap
    split <;> omega
  have co : 4*ordinary s h t+22*s+44 ≤ 26*x+9*h := by unfold ordinary;omega
  have ch : 16*(h/16) ≤ h := Nat.mul_div_le _ _
  have gap : z+6≤4*(ordinary s h t-ordinary s (h-1) t0) := by unfold ordinary;omega
  have vh : s+3*h≤x+44 := by omega
  have lx : s+h≤x+2 := by omega
  have vh2 : s+2*h≤x+16 := by omega
  clear w prev inf v v2
  have rd : 9≤Layout.Compact.rebate h := by
    unfold Layout.Compact.rebate; split_ifs <;> decide
  rcases lc with l|l|l <;> linarith

theorem estimate (a : 24≤s) (p : 2≤h) :
    10*(paddedWidth h (depths s h)+h+4+Layout.Compact.volume h (paddedWidth h (depths s h))+cut s h+96)≤459*(cut s h-cut s (h-1)) := by
  by_cases small : s=24 ∧ h<26
  · rw [small.1,cut,cut,ite_eq_left (by omega),ite_eq_left (by omega)]
    exact ((initial_ok h small.2).2 (by omega)).2
  have r : 1≤h-1 := by omega
  have m := depth_linear a (show 1≤h by omega)
  have f := (geom s (h-1)).2
  have x := (step s r).2
  have t := total_succ (depths s) (h-1-1)
  rw [Nat.sub_add_cancel (by omega : 1≤h),total_paid] at f
  rw [Nat.sub_add_cancel (by omega : 1≤h)] at x
  rw [Nat.sub_add_cancel r,total_paid,total_paid] at t
  have u := routine a p (lower_after a (by omega : 1≤h)) m f x t (lower_short a (by omega))
  have k := cut_le (s:=s) (h:=h-1)
  rw [cut,ite_eq_right small]
  have rd : Layout.Compact.rebate h≤35 := by unfold Layout.Compact.rebate; split_ifs <;> decide
  unfold Layout.Compact.volume
  omega

theorem cut_mono (a : 24≤s) (p : 1≤t) (l : t≤h) : cut s t≤cut s h := by
  induction l
  · exact le_rfl
  · rename_i h e ih
    change t≤h at e
    have := estimate a (by omega : 2≤h+1)
    rw [Nat.add_sub_cancel] at this
    change cut s t ≤ cut s (h+1)
    omega

def bill (s b h x : ℕ) :=
  paddedWidth h x+Layout.Compact.volume h (paddedWidth h x)+fin s h x+192+4*(b+(11*s+251))+b/30

-- Only heights reached by the final tests need the reserve from earlier digits.
def carry (s b h : ℕ) :=
  min 12 (min (slack s (h-1)) (b-accumulated s h)/2)

def finalCount (s b h : ℕ) := fin s h (depths s h)+carry s b h

theorem carry_le : carry s b h≤12 := min_le_left _ _

theorem carry_paid : 2*carry s b h ≤ min (slack s (h-1)) (b-accumulated s h) := by
  unfold carry
  omega

-- Charge the carry forced by the first admissible bucket before bounding
-- the two-letter increments within a single height.
def seedCarry (h : ℕ) := (476-accumulated 24 h)/2

set_option maxHeartbeats 6500000 in
theorem last_small : ∀ h<42, 476<accumulated 24 (h+1) →
    (24 ≤ slack 24 (h-1) ∧
     10*bill 24 (accumulated 24 (h+1)-1) h (depths 24 h) ≤
       459*(fin 24 h (depths 24 h)-cut 24 (h-1))+7000+449*12 ∧
     (476 ≤ accumulated 24 h+23 →
       10*bill 24 (accumulated 24 h+1+2*seedCarry h) h (depths 24 h) ≤
         459*(fin 24 h (depths 24 h)-cut 24 (h-1))+7000+449*seedCarry h)) := by
  decide

theorem bill_shift {b' q : ℕ} (p : b ≤ b'+2*q) :
    bill s b h x ≤ bill s b' h x+9*q := by
  unfold bill
  omega

theorem small_charge (v : h<42) (g : 476≤b) (l : b<accumulated 24 (h+1)) :
    10*bill 24 b h (depths 24 h) ≤ 459*(fin 24 h (depths 24 h)-cut 24 (h-1))+7000+449*carry 24 b h := by
  obtain ⟨credit,high,low⟩ := last_small h v (by omega)
  by_cases z : 24 ≤ b-accumulated 24 h
  · have eq : carry 24 b h = 12 := by unfold carry;omega
    rw [eq]
    refine le_trans ?_ high
    have d := bill_shift (s:=24) (h:=h) (x:=depths 24 h) (b:=b)
      (b':=accumulated 24 (h+1)-1) (q:=0) (by omega)
    simpa only [Nat.mul_zero,Nat.add_zero] using Nat.mul_le_mul_left 10 d
  specialize low (by omega)
  have start : seedCarry h ≤ carry 24 b h := by unfold seedCarry carry;omega
  have shift : b ≤ accumulated 24 h+1+2*seedCarry h+2*(carry 24 b h-seedCarry h) := by
    unfold carry seedCarry
    omega
  have v := bill_shift (s:=24) (h:=h) (x:=depths 24 h) shift
  omega

theorem last_general (a : 24≤s) (p : 2≤h) (v : s+3*(h-1)≤x+41)
    (w : t+26*s≤26*x+25) (prev : x≤z+(z+25)/26) (inf : t=t0+z)
    (cb : 26*b+676*s ≤ 729*x+675) (far : 3276*s≤729*x+675) (long : 65520≤729*x+675) :
    10*bill s b h x ≤ 459*(fin s h x-ordinary s (h-1) t0)+7000 := by
  have cz : 26*x ≤ 27*z+25 := by omega
  have cp : 4*ordinary s (h-1) t0+22*s+z+53 ≤ 26*x+9*h := by unfold ordinary;omega
  have lc : 10*paddedWidth h x ≤ 11*x+10 := by unfold paddedWidth cap; split <;> omega
  have v0 : s+3*h ≤ x+44 := by omega
  have cb3 : b/30*30≤b := Nat.div_mul_le_self _ _
  have ch : 16*(h/16)≤h := Nat.mul_div_le _ _
  have cc : 6*(paddedWidth h x/6)≤paddedWidth h x := Nat.mul_div_le _ _
  have ft : 26*x+250+Layout.refund h≤2*fin s h x+expense s h x+15*s+h+2 := by
    unfold fin budget
    omega
  have vm : Layout.Compact.volume h (paddedWidth h x)+Layout.Compact.rebate h = 2*paddedWidth h x+6*(h/16)+69 := by
    have r : Layout.Compact.rebate h≤35 := by unfold Layout.Compact.rebate; split_ifs <;> decide
    unfold Layout.Compact.volume
    omega
  have ex : expense s h x ≤ Layout.Compact.volume h (paddedWidth h x)+paddedWidth h x/6+3*(s-15)+353 := by
    have r := Layout.Compact.trial_le (paddedWidth h x)
    unfold expense
    omega
  have min : s-15+15=s := by omega
  have diff : fin s h x ≤ fin s h x-ordinary s (h-1) t0+ordinary s (h-1) t0 := by omega
  unfold bill
  clear p prev w inf v
  have rd : 9 ≤ Layout.Compact.rebate h := by unfold Layout.Compact.rebate;split_ifs <;> decide
  have r := Nat.zero_le (Layout.refund h)
  linarith

theorem last (r : Reach s b h) :
    10*(bill s b h (depths s h)+carry s b h) ≤459*(finalCount s b h-cut s (h-1))+7000 := by
  have a := r.base
  have p := r.high
  have cb := r.ceiling_plus
  have y := r.far
  have u := lower_after a r.pos
  have g := r.large
  have fund := (cut_mono a (show 1≤h-1 by omega) (Nat.sub_le h 1)).trans (bounds a r.pos).2.1
  unfold finalCount
  by_cases sm : s=24 ∧ h<42
  · have l := r.full
    rw [total_paid] at l
    rw [sm.1] at l g fund ⊢
    have d := small_charge sm.2 g l
    omega
  have high : s = 24 → 108≤depths s h := by
    intro e
    subst s
    exact le_trans (by decide : 108 ≤ depths 24 42) (depths_mono 24 (by omega : 42≤h))
  have e : 3276*s≤729*depths s h+675 := by omega
  have long : 65520≤729*depths s h+675 := by omega
  have j : 1≤h-1 := by omega
  have x := (step s j).2
  have w := total_succ (depths s) (h-1-1)
  have f := (geom s (h-1)).2
  rw [Nat.sub_add_cancel r.pos,total_paid] at f
  rw [Nat.sub_add_cancel r.pos] at x
  rw [Nat.sub_add_cancel j,total_paid,total_paid] at w
  have z := last_general a p u f x w cb e long
  have k := cut_le (s:=s) (h:=h-1)
  omega

end Calibrate

end Barrier.Lift.Growth
