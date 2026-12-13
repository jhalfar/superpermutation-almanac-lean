import Sharp.Samples

open Finset
namespace TwoErasures

namespace Census
open Deletion

variable {M w x y j k t N R h d : ℕ}

variable {S I : Finset ℕ}


def hits (I : Finset ℕ) (f : Sample t) : Finset (Fin t) :=
  univ.filter (fun i => f i ∈ I)

@[simp] theorem mem_hits {f : Sample t} {i} : i ∈ hits I f ↔ f i ∈ I := by simp [hits]

def prescribed (S I : Finset ℕ) (U : Finset (Fin t)) : Finset (Sample t) :=
  Fintype.piFinset (fun i => if i ∈ U then I else S \ I)

theorem prescribed_card (inc : I ⊆ S) (U : Finset (Fin t)) :
    (prescribed S I U).card=I.card^U.card*(S.card-I.card)^(t-U.card) := by
  rw [prescribed,Fintype.card_piFinset]
  simp only [apply_ite Finset.card,card_sdiff_of_subset inc]
  rw [prod_ite (p:=fun i => i∈U) (fun _ => I.card) (fun _ => S.card-I.card),
    filter_mem_eq_inter,univ_inter,filter_notMem_eq_sdiff,prod_const,prod_const,card_sdiff_of_subset
    (subset_univ _),card_univ,Fintype.card_fin]

def exact_hits (t : ℕ) (S I : Finset ℕ) (j : ℕ) : Finset (Sample t) :=
  (univ.powersetCard j).biUnion (prescribed S I)

def few (t : ℕ) (S I : Finset ℕ) : Finset (Sample t) :=
  (range 3).biUnion (exact_hits t S I)

theorem not_few {f : Sample t} (a : f ∈ cube t S) (ok : f∉few t S I) : 3 ≤ (hits I f).card := by
  by_contra! h
  apply ok
  refine mem_biUnion.mpr ⟨_,mem_range.mpr h,mem_biUnion.mpr ⟨hits I f,
    mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,?_⟩⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  split
  · exact mem_hits.mp (by assumption)
  rename_i e
  exact mem_sdiff.mpr ⟨mem_cube.mp a _,fun u => e (mem_hits.mpr u)⟩

theorem card_exact_hits {e : ℕ} (inc : I ⊆ S) (pos : 1 ≤ e)
    (bound : t*I.card ≤ e*(S.card-I.card)) (jt : j ≤ t) (js : j ≤ 2) :
    (exact_hits t S I j).card ≤ e^2*(S.card-I.card)^t := by
  apply (card_biUnion_le_card_mul _ _ (I.card^j*(S.card-I.card)^(t-j))
    (fun U h => by rw [prescribed_card inc,(mem_powersetCard.mp h).2])).trans
  rw [card_powersetCard,card_univ,Fintype.card_fin]
  apply (Nat.mul_le_mul_right _ (Nat.choose_le_pow t j)).trans
  rw [←mul_assoc,←mul_pow]
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bound j)).trans
  rw [mul_pow,mul_assoc,←pow_add,Nat.add_sub_of_le jt]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos js)

theorem card_few {e : ℕ} (inc : I ⊆ S) (pos : 1 ≤ e) (tp : 2 ≤ t)
    (bound : t*I.card ≤ e*(S.card-I.card)) :
    (few t S I).card ≤ 3*(e^2*(S.card-I.card)^t) := by
  apply (card_biUnion_le_card_mul _ _ (e^2*(S.card-I.card)^t) ?_).trans
  · rw [card_range]
  intro j hj
  rw [mem_range] at hj
  exact card_exact_hits inc pos bound (by omega) (by omega)
#print axioms TwoErasures.Census.card_few
end Census
end TwoErasures
