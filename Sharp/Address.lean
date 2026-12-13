import Sharp.Decode

open Finset

namespace TwoErasures

variable {t d : ℕ}

def redundant (x : Vec t) : Vec (t+2) :=
  Fin.cons (α := fun _ => ℤ) (∑ i, (i.val+1:ℤ)*x i)
    (Fin.cons (α := fun _ => ℤ) (-(∑ i, (i.val+2:ℤ)*x i)) x)

theorem parity (x : Vec t) : (∑ j, redundant x j) = 0 ∧
    (∑ j, (j.val:ℤ)*redundant x j) = 0 := by
  constructor
  · rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp only [redundant,Fin.cons_zero,Fin.cons_succ]
    rw [←add_assoc, ← sub_eq_add_neg, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_eq_zero fun i _ => by ring
  · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp [redundant,add_assoc]

theorem repair (x y : Vec t) (u v : Fin (t+2))
    (h : ∀ i, i≠u → i≠v → redundant x i=redundant y i) : x=y := by
  let w (i) := redundant x i - redundant y i
  have e : (∑ i, w i)=0 := by
    simp [w,sum_sub_distrib,(parity x).1,(parity y).1]
  have f : (∑ i, ((i.val:ℤ)-u.val)*w i)=0 := by
    simp only [sub_mul,sum_sub_distrib,←mul_sum,e,mul_zero,sub_zero]
    simp [w,mul_sub,sum_sub_distrib,(parity x).2,(parity y).2]
  have off (i) (ne : i≠u) : w i = 0 := by
    by_cases g : i=v
    · subst v
      rw [sum_eq_single i] at f
      · exact (mul_eq_zero.mp f).resolve_left (sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne ne))
      · intro j _ c
        by_cases k : j=u
        · simp [k]
        · simp [w,h j k c]
      · simp
    · exact sub_eq_zero.mpr (h i ne g)
  have all (i) : w i = 0 := by
    by_cases g : i=u
    · subst i
      rwa [sum_eq_single u (fun j _ c => off j c) (by simp)] at e
    exact off i g
  funext i
  simpa [w,redundant] using sub_eq_zero.mp (all i.succ.succ)

theorem redundant_bound (x : Vec t) (h : ℤ) (nn : 0≤h) (b : ∀ i, |x i| ≤ h)
    (j : Fin (t+2)) : |redundant x j| ≤ ((t:ℤ)+2)^2*h := by
  have check (c : ℤ) (a : 1≤c) (d : c≤2) : |∑ i, (i.val+c)*x i| ≤ ((t:ℤ)+2)^2*h := by
    refine le_trans (abs_sum_le_sum_abs ..) ?_
    have term (i : Fin t) : |(i.val+c)*x i| ≤ ((t:ℤ)+2)*h := by
      rw [abs_mul,abs_of_nonneg (show 0 ≤ (i.val:ℤ)+c by omega)]
      exact mul_le_mul (by omega) (b i) (abs_nonneg _) (by omega)
    refine le_trans (sum_le_card_nsmul _ _ _ (fun i _ => term i)) ?_
    simp only [card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) nn
  refine Fin.cases (by simpa [redundant] using check 1 (by decide) (by decide)) ?_ j
  intro k
  refine Fin.cases (by simpa [redundant] using check 2 (by decide) (by decide)) ?_ k
  intro i
  simp only [redundant,Fin.cons_succ]
  exact (b i).trans (le_mul_of_one_le_left nn (one_le_pow₀ (by omega)))

theorem redundant_sub (x y : Vec t) (j : Fin (t+2)) :
    redundant x j - redundant y j = redundant (x-y) j := by
  refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun i => ?_) k) j
  all_goals simp [redundant, mul_sub, sum_sub_distrib]
  ring

variable {h s D : ℕ}

open Sweep.Grid

theorem point_step (p : 0<h) (i : ℕ) (u : Fin d) (lt : i+1 < h^d) :
    |point h d (i+1) u - point h d i u| ≤ 1 := by
  have b : (point h d (i+1) u - point h d i u)^2 ≤ 1 := calc
    _ ≤ Sweep.Grid.sq (point h d (i+1) - point h d i) :=
      single_le_sum (f:=fun a => ((point h d (i+1)-point h d i) a)^2)
        (fun _ _ => sq_nonneg _) (mem_univ u)
    _ = _ := step p i lt
  rw [abs_le]
  constructor <;> nlinarith

theorem point_near (p : 0<h) {i j : ℕ} (u : Fin d)
    (li : i < h^d) (lj : j < h^d) (lo : i ≤ j+2) (hi : j ≤ i+2) :
    |point h d j u - point h d i u| ≤ 2 := by
  wlog le : i≤j
  · exact (abs_sub_comm ..).trans_le (this p u lj li hi lo (by omega))
  rcases Nat.eq_or_lt_of_le le with c|c
  · simp [c]
  have b := abs_le.mp (point_step p i u (by omega))
  rcases (show i+1 = j ∨ i+2 = j by omega) with e|e
  · rw [←e,abs_le]
    omega
  · have := abs_le.mp (point_step p (i+1) u (by omega))
    rw [←e,abs_le]
    rw [show i+2=i+1+1 by omega]
    omega

def fold (i : Fin s) : ℕ := min (2*i.val) (2*s-1-2*i.val)

theorem fold_lt (i : Fin s) : fold i < s := by
  unfold fold
  omega

theorem fold_inj {i j : Fin s} (e : fold i = fold j) : i=j := by
  unfold fold at e
  omega

def Next (a b : Fin s) : Prop :=
  a=b ∨ b.val+1=a.val ∨ b.val+1=s ∧ a.val=0

theorem fold_near {a b : Fin s} (e : Next a b) :
    fold a ≤ fold b + 2 ∧ fold b ≤ fold a + 2 := by
  unfold Next at e
  unfold fold
  omega
end TwoErasures
