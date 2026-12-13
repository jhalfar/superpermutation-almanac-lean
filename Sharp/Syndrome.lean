import Sharp.Threshold

open Finset

namespace TwoErasures

namespace QuotientGrid


variable {d s l h m L p D : ℕ}

def syn (v : Vec d) : ℤ := ∑ i, (i.val+1:ℤ)*v i

theorem syn_add (x y : Vec d) : syn (x+y)=syn x+syn y := by
  simp [syn,mul_add,sum_add_distrib]

theorem syn_sub (x y : Vec d) : syn (x-y)=syn x-syn y := by
  simp [syn,mul_sub,sum_sub_distrib]

theorem square_nonneg (v : Vec d) : 0 ≤ square v :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem axis (v : Vec d) (small : square v ≤ 1) {i : Fin d} (ne : v i≠0) :
    (v i=1 ∨ v i= -1) ∧ (∀ j, j≠i → v j=0) ∧ syn v=(i.val+1:ℤ)*v i := by
  have b := single_le_sum (f:=fun i => (v i)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have a : (v i)^2 ≤ 1 := b.trans small
  have h : v i=1 ∨ v i= -1 := by
    have := sq_abs (v i)
    rcases lt_or_gt_of_ne ne with u|u <;> first | left; nlinarith | right; nlinarith
  have u (j) (t : j≠i) : v j=0 := by
    have g : (v j)^2+(v i)^2 ≤ square v := by
      rw [←sum_pair (f:=fun j => (v j)^2) t]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    rcases h with e|e <;> rw [e] at g <;> nlinarith
  refine ⟨h,u,?_⟩
  exact sum_eq_single i (fun j _ n => by rw [u j n,mul_zero]) (by simp)

theorem syn_small (v : Vec d) (small : square v ≤ 1) :
    -(d:ℤ) ≤ syn v ∧ syn v ≤ (d:ℤ) := by
  by_cases z : v=0
  · simp [z,syn]
  obtain ⟨i,u⟩ := Function.ne_iff.mp z
  obtain ⟨h,_,eq⟩ := axis v small u
  rcases h with e|e <;> rw [eq,e] <;> simp only [mul_neg,mul_one] <;> omega

theorem syn_eq (v w : Vec d) (a : square v ≤ 1) (b : square w ≤ 1) (eq : syn v=syn w) :
    v=w := by
  funext i
  by_contra e
  wlog i1 : v i≠0 generalizing v w
  · exact this w v b a eq.symm (Ne.symm e) (by omega)
  obtain ⟨h,_,q⟩ := axis v a i1
  by_cases z : w=0
  · simp [z,syn] at eq
    change syn v=0 at eq
    rcases h with t|t <;> rw [q,t] at eq <;> simp only [mul_neg,mul_one] at eq <;> omega
  obtain ⟨j,l⟩ := Function.ne_iff.mp z
  obtain ⟨g,_,r⟩ := axis w b l
  have ij : i=j := by
    rcases h with t|t <;> rcases g with y|y <;>
      rw [q,r,t,y] at eq <;> simp only [mul_neg,mul_one] at eq <;> omega
  subst j
  rcases h with t|t <;> rcases g with y|y <;>
    rw [q,r,t,y] at eq <;> simp only [mul_neg,mul_one] at eq <;> omega
#print axioms TwoErasures.QuotientGrid.syn_eq

theorem cheapest (v w : Vec d) (a : square v ≤ 1) (c : ((2:ℤ)*d+1) ∣ syn w - syn v) :
    square v ≤ square w ∧ (square v=square w → v=w) := by
  by_cases b : square w ≤ 1
  · have hh := syn_small v a
    have gg := syn_small w b
    have eq := Int.eq_zero_of_abs_lt_dvd c (by rw [abs_lt]; omega)
    have := syn_eq v w a b (sub_eq_zero.mp eq).symm
    simp [this]
  · omega

def check (x : Vec d) (t : ℤ) := 2*syn x+t

theorem same_check {x a : Vec d} {i j : ℤ} (hi : 0 ≤ i ∧ i ≤ 1) (hj : 0 ≤ j ∧ j ≤ 1)
    (key : (2*(2*(d:ℤ)+1)) ∣ check x i-check a j) :
    i=j ∧ (2*(d:ℤ)+1) ∣ syn x - syn a := by
  obtain ⟨z,hz⟩ := key
  unfold check at hz
  rw [mul_assoc] at hz
  exact ⟨by omega,z,by omega⟩
#print axioms TwoErasures.QuotientGrid.same_check

theorem decode_energy {A B X Y f : Vec d}
    (unit : square f ≤ 1) (near : square (B-A) ≤ 1)
    (left : (2*(d:ℤ)+1) ∣ syn X - syn A)
    (right : (2*(d:ℤ)+1) ∣ syn Y - syn B)
    (eq : square (X-A+f)+square (Y-A)=square f+square (B-A)) :
    X=A ∧ Y=B := by
  have l := cheapest f (X-A+f) unit (by rw [syn_add,syn_sub,add_sub_cancel_right]; exact left)
  have r := cheapest (B-A) (Y-A) near (by rw [syn_sub,syn_sub,sub_sub_sub_cancel_right]; exact right)
  have h := l.2 (by omega)
  have e := r.2 (by omega)
  have h0 : X-A=0 := add_right_cancel (show X-A+f=0+f by rw [← h,zero_add])
  exact ⟨sub_eq_zero.mp h0, (sub_left_inj.mp e).symm⟩
#print axioms TwoErasures.QuotientGrid.decode_energy

theorem balance (A B X Y f F : Vec d) (linear : X-A+(Y-B)+f+F=0)
    (quadratic : square X-square A+(square Y-square B)+2*inner X f+2*inner A F=0) :
    square (X-A+f)+square (Y-A)=square f+square (B-A) := by
  have e : square (X-A+f)+square (Y-A)-(square f+square (B-A)) =
      square X-square A+(square Y-square B)+2*inner X f+2*inner A F -
      2*inner A (X-A+(Y-B)+f+F) := by
    simp only [inner,square,Pi.sub_apply,Pi.add_apply,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [linear,inner_zero_right,quadratic,mul_zero,sub_zero] at e
  exact sub_eq_zero.mp e
#print axioms TwoErasures.QuotientGrid.balance
end QuotientGrid
end TwoErasures
