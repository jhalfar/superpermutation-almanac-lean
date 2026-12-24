-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.Calibration

/-! Existence of the layout and of its display space with the
required cost bounds, simultaneously for every choice of tags. -/
namespace Barrier.Lift.Growth
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring _root_.Barrier.Lift.Layout
open scoped Classical
set_option synthInstance.maxSize 4096
variable {S H n j i k l h g t B : ℕ} {b d m : Width}


def tests (S B H : ℕ) : Width := fun h =>
  if h=0 then 0 else if h<H then Calibrate.cut S h else Calibrate.finalCount S B H

theorem tests_one (a : 2≤H) : tests S B H 1 = S-15 := by
  rw [tests, ite_eq_right (by decide : (1:ℕ)≠0), ite_eq_left (show 1<H from a), Calibrate.cut]
  split
  · rename_i g
    rw [g.1]
    decide
  simp [Calibrate.ordinary,accumulated]

theorem tests_mono (a : 24 ≤ S) (H : ℕ) : Monotone (tests S B H) := by
  intro i j e
  by_cases z : i=0
  · rw [z,tests,ite_eq_left rfl]
    exact Nat.zero_le _
  have p : 1 ≤ i := by omega
  rw [tests,ite_eq_right z,tests,ite_eq_right (by omega : j≠0)]
  by_cases y : j < H
  · rw [ite_eq_left y,ite_eq_left (show i<H by omega)]
    exact Calibrate.cut_mono a p e
  rw [ite_eq_right y]
  split
  · rename_i w
    exact (Calibrate.cut_mono a p w.le).trans ((Calibrate.bounds a (by omega)).2.1.trans (Nat.le_add_right _ _))
  exact le_rfl

theorem tests_size (a : 24≤S) (p : 1≤h) (u : h≤H) :
    S-15 ≤ tests S B H h ∧ tests S B H h ≤ Calibrate.finalCount S B h := by
  have v := Calibrate.bounds a p
  rw [tests,ite_eq_right (by omega : h≠0)]
  have l : Calibrate.fin S h (depths S h) ≤ Calibrate.finalCount S B h := Nat.le_add_right _ _
  split
  · exact ⟨v.1,v.2.1.trans l⟩
  rename_i e
  rw [show H=h by omega]
  exact ⟨v.1.trans (v.2.1.trans l),le_rfl⟩

theorem final_size (a : 24≤S) (p : 1≤h) :
    Calibrate.finalCount S B h ≤ 16*depths S h := by
  have v := depth_linear a p
  have y : Calibrate.budget S h (depths S h)≤30*depths S h := by
    unfold Calibrate.budget refund
    split <;> omega
  have z := Calibrate.carry_le (s:=S) (b:=B) (h:=h)
  unfold Calibrate.finalCount Calibrate.fin
  omega

theorem spend (a : 24≤S) (p : 1≤h) (u : h≤H) :
    2*tests S B H h ≤ 2*Calibrate.fin S h (depths S h)+
       (total (digits S B H) (h-1)-accumulated S (h-1)) := by
  rw [tests,ite_eq_right (by omega : h≠0)]
  split
  · have := (Calibrate.bounds a p).2.1
    omega
  rename_i e
  rw [show H=h by omega,digits,fill_eq,total_paid,total_paid,Calibrate.finalCount]
  have z := Calibrate.carry_paid (s:=S) (b:=B) (h:=h)
  omega

theorem eight_power (y : ℕ) (p : 6 ≤ y) : 102*(y+1) ≤ 3^y := by
  induction y, p using Nat.le_induction
  · decide
  case succ y hy ih =>
    rw [pow_succ]
    omega

theorem tests_fits (a : Reach S B H) (p : 1≤h) (q : h≤H) : _root_.Barrier.Lift.Layout.Fits (digits S B H) (upper S) (tests S B H) h := by
  have u := (tests_size (B:=B) a.base p q).2
  have v := depth_linear a.base p
  have w := a.base
  have paid := spend (B:=B) a.base p q
  have size := final_size (B:=B) a.base p
  obtain ⟨_,_,_,pays⟩ := Calibrate.bounds a.base p
  refine ⟨?_,?_,Calibrate.upper_charged a.base p⟩
  · rw [upper_at _ p]
    have x := initial (S:=S) p
    have y : depths S h + 1 ≤ paddedWidth h (depths S h) := by unfold paddedWidth cap;omega
    have big := upper_big a.base h
    rw [upper_at _ p] at big
    unfold Layout.Compact.trialWidth
    split
    · norm_num
      omega
    by_cases small : paddedWidth h (depths S h)/6 ≤ 5
    · have eq : paddedWidth h (depths S h)/6 = 5 := by omega
      rw [eq]
      have c := Calibrate.carry_le (s:=S) (b:=B) (h:=h)
      have rd : Layout.Compact.rebate h ≤ 35 := by unfold Layout.Compact.rebate; split_ifs <;> decide
      unfold Calibrate.finalCount Calibrate.fin Calibrate.expense Calibrate.budget refund Layout.Compact.volume at u
      split at u <;> omega
    apply le_trans _ (eight_power _ (by omega))
    omega
  rw [budgetAt,allowance_eq a.base,tests_one a.high,upper_at _ p]
  have z : depths S h = S+accumulated S (h-1)/26 := by
    conv => lhs;rw [←Nat.sub_add_cancel p,depths]
  have m := total_lower S B H (h-1)
  rw [total_paid] at m
  have r := Nat.mod_add_div (accumulated S (h-1)) 26
  unfold Calibrate.expense Calibrate.budget at pays
  unfold total at m paid
  unfold extra
  omega

theorem tests_power (h : ℕ) (p : 4 ≤ h) : 16*h≤3^h := by
  induction h, p using Nat.le_induction
  · decide
  case succ h ph ih =>
    rw [pow_succ]
    omega

theorem final_tests (a : Reach S B H) (v : t≤3^(S+245)) : tests S B H H*t≤3^B := by
  have u := (tests_size (B:=B) a.base a.pos le_rfl).2
  have size := final_size (B:=B) a.base a.pos
  have f := initial (S:=S) a.pos
  have w := a.base
  have l := tests_power (depths S H) (by omega)
  refine le_trans (Nat.mul_le_mul (by omega : tests S B H H≤3^depths S H) v) ?_
  rw [←pow_add]
  rw [← Nat.add_assoc]
  exact Nat.pow_le_pow_right (by decide) a.floorFat

theorem gap_budget (a : SizedTrack S i n B H) (u : n≤2*g) (v : t≤3^(S+245)) :
    tests S B H H*t+(i+1)^4*(∑ h∈Icc 1 H,
      (edges (arity (digits S B H)) H h).card*3^(budgetAt (digits S B H) (upper S) h))≤g := by
  have h := Nat.mul_le_mul_left ((i+1)^4) (pay_all a.toReach)
  have y := final_tests a.toReach v
  have l : 3^B≤(i+1)^4*(capital S*3^B) :=
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (a:=3) (n:=extra S) (by decide))).trans
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  have r := a.lower
  have swap (x y z : ℕ) : 4*x*y*z = 4*(y*(x*z)) := by ac_rfl
  change 4*capital S*(i+1)^4*3^B ≤ n at r
  rw [swap] at r
  omega

theorem room (a : SizedTrack S i n B H) (u : n≤2*g) (l : 0<t) (v : t≤3^(S+245)) :
    Room (arity (digits S B H)) (setup (digits S B H) H) (digits S B H) (upper S) (tests S B H)
      g t n i := by
  refine ⟨dimensions a.toReach,fun _ h _ => digits_big a.base h,counter a.toReach a.scale,
    tests_mono a.base H,?_,l,?_,gap_budget a u v⟩
  · exact fun _ p q => tests_fits a.toReach p q
  rw [tests_one a.toReach.high,show S-15+260=S+245 by have := a.base;omega]
  exact v

theorem priced (a : SizedTrack S i n B H) :
    n≤(12*capital S)*(i+1)^4*volume (digits S B H) H := by
  rw [digits_volume a.toReach]
  apply a.upper.le.trans
  rw [price];exact le_of_eq (by ring)

-- Keep the factor from the free register count when bounding the cost of a sweep.
theorem paid_volume {K : Arity} {c : Config} (a : Sized K c d b) :
    rent (d 0)*volume d c.H*(stock K c).free.card ≤ 64*(deck K c d).card := by
  rw [deck_card a,free_card,Nat.mul_left_comm _ 64]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (phase_card _).1))


theorem scale_fee {C N V F R X k : ℕ} (a : R*V*F ≤ 64*X) (b : 64*N≤C*R*V*k) :
    N*F ≤ C*k*X := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<64)
  rw [←Nat.mul_assoc]
  refine (Nat.mul_le_mul_right _ b).trans ?_
  calc
    _ = C*k*(R*V*F) := by ac_rfl
    _ ≤ C*k*(64*X) := Nat.mul_le_mul_left _ a
    _ = _ := by ac_rfl

theorem paid_pressure {s C : ℕ} {D : Mount Display g s t} (a : Equipped D d b n)
    {α : Type} (tag : α → Triad.Tag s) (L : Gap.Labels α) (l : 1≤L.size)
    (h : 64*n≤C*rent (d 0)*volume d D.c.H*(i+1)^4) :
    (a.press tag L l).high ((C:ℝ)*((i:ℝ)+1)^4) := by
  change (n:ℝ)*(stock D.K D.c).free.card ≤ C*((i:ℝ)+1)^4*(deck D.K D.c d).card
  exact_mod_cast scale_fee (paid_volume a.sizing) h

theorem heads_exact : heads.card=3^8 :=
  (pad_card _).trans (congrArg₂ (fun a b : ℕ => a^b) (ZMod.card 3) grid_size)

def sweepFee (S : ℕ) := 3^(3*S+359)

theorem prepaid (a : SizedTrack S i n B H) :
    64*n≤sweepFee S*rent (digits S B H 0)*volume (digits S B H) H*(i+1)^4 := by
  have r : 64*(12*capital S) ≤ sweepFee S*rent (digits S B H 0) := by
    rw [rent,heads_exact,show digits S B H 0=register S from rfl,capital,←Nat.mul_assoc]
    refine (Nat.mul_le_mul_right _ (by decide : 64*12 ≤ 3^7)).trans ?_
    rw [sweepFee,←pow_succ,←pow_add,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold extra register;omega)
  refine (Nat.mul_le_mul_left 64 (priced a)).trans ?_
  rw [←Nat.mul_assoc,←Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ r)).trans_eq (Nat.mul_right_comm _ _ _)


def minChance (S : ℕ) := delta (register S)
def maxFee (S : ℕ) : ℝ := sweepFee S

structure Ticketed (S g n i t : ℕ) where
  B : ℕ
  H : ℕ
  track : SizedTrack S i n B H
  anchors : n≤2*g
  positive : 0<t
  trials : t≤3^(S+245)

namespace Ticketed
variable (F : Ticketed S g n i t)
abbrev s := tests S F.B F.H F.H
abbrev K := arity (digits S F.B F.H)
abbrev c := setup (digits S F.B F.H) F.H

theorem rooms : Room F.K F.c (digits S F.B F.H) (upper S) (tests S F.B F.H) g t n i :=
  room F.track F.anchors F.positive F.trials

variable {α : Type} (tag : α → Tag F.s) (L : Gap.Labels α) (l : 1≤L.size)
def press : Press α g n Display FreeData := F.rooms.equipment.press tag L l

theorem low : (F.press tag L l).low (minChance S) := F.rooms.equipment.low tag L l

theorem high : (F.press tag L l).high (maxFee S*((i:ℝ)+1)^4) :=
  paid_pressure F.rooms.equipment tag L l (prepaid F.track)

end Ticketed
end
end Barrier.Lift.Growth
