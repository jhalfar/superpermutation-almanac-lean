import Sharp.Order

open Finset
namespace TwoErasures

namespace Census
open Deletion

variable {M k R t w c : ℕ}


variable {d s A : ℕ}

theorem large_color {ι C : Type} [Fintype C] [Nonempty C] (T : Finset ι) (g : ι → C) :
    ∃ U : Finset ι, U ⊆ T ∧ (∀ x ∈ U, ∀ y ∈ U, g x=g y) ∧ T.card ≤ Fintype.card C*U.card := by
  classical
  let fiber (c : C) := T.filter (fun x => g x=c)
  obtain ⟨c,_,best⟩ := exists_max_image univ (fun j => (fiber j).card) univ_nonempty
  refine ⟨fiber c,filter_subset _ _,fun _ a _ b => (mem_filter.mp a).2.trans (mem_filter.mp b).2.symm,?_⟩
  rw [card_eq_sum_card_fiberwise (f:=g) (t:=univ) (fun _ _ => mem_univ _)]
  simpa only [smul_eq_mul,card_univ] using sum_le_card_nsmul _ _ _ best

theorem scale_color {a b u c x : ℕ}
    (l : x ≤ d*k.factorial*a) (r : a ≤ ((w+1)*(2*k)*c)*b)
    (e : b*(k+1).factorial ≤ 2*u) (h : 16*d*(w+1)*c ≤ A*k) : 4*x ≤ A*k*u := by
  rw [Nat.factorial_succ] at e
  have pe : b*(k*k.factorial) ≤ 2*u :=
    (Nat.mul_le_mul_left b (Nat.mul_le_mul_right _ (Nat.le_succ k))).trans e
  apply (Nat.mul_le_mul_left 4 (l.trans (Nat.mul_le_mul_left _ r))).trans
  apply le_trans _ (Nat.mul_le_mul_right u h)
  nlinarith only [Nat.mul_le_mul_left (8*d*(w+1)*c) pe]

theorem Abundant.choose (a : Abundant M (2*s) R d) (hk : 0 < 2*s)
    (div : 2*s+1 ∣ M) (bound : M ≤ 2^w) {C : Type} [Fintype C] (paint : Vec (2*s) → C)
    (det : Detected s (2*R) paint) (h : 16*d*(w+1)*Fintype.card C ≤ A*(2*s)) :
    Supply M (2*s) A := by
  obtain ⟨T,valid,big⟩ := a
  let _ : NeZero (2*s) := ⟨hk.ne'⟩
  let _ : Nonempty C := ⟨paint (fun _ => 0)⟩
  obtain ⟨U,sub,same,size⟩ := large_color T (fun q => (stamp w q,paint (gaps M q)))
  rw [Fintype.card_prod,summary_card] at size
  obtain ⟨V,f,step⟩ := family paint hk div det bound U (fun x u => valid _ (sub u))
    (fun x i y j => Prod.mk.inj (same _ i _ j))
  exact ⟨R,V,f,scale_color big size step h⟩
#print axioms TwoErasures.Census.Abundant.choose
end Census
end TwoErasures
