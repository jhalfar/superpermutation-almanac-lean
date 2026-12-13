import Sharp.Few

open Finset
namespace TwoErasures

namespace Census
open Deletion

variable {M w x y j k t N R h d : ℕ}

variable {S I : Finset ℕ}


variable {a b H c : ℕ}

def interval (a j : ℕ) := Ico a (a+j)

@[simp] theorem interval_card (a j : ℕ) : (interval a j).card=j := by
  simp [interval]

@[simp] theorem interval_mem : x ∈ interval a j ↔ a ≤ x ∧ x < a+j := mem_Ico

def miss (t b H : ℕ) (S : Finset ℕ) : Finset (Sample (t+1)) :=
  extend S (fun x => if x+1+2*H ≤ b then few t S (interval (x+1) (2*H)) else ∅)

theorem after_hit {f : Sample (t+1)}
    (fs : f ∈ cube (t+1) S) (pass : f∉miss t b H S)
    (i : Fin (t+1)) (l : f i+1+2*H ≤ b) :
    3 ≤ (hits (interval (f i+1) (2*H)) f).card := by
  have a : rest i f ∈ cube t S := mem_cube.mpr (fun x => mem_cube.mp fs _)
  have g : rest i f ∉ few t S (interval (f i+1) (2*H)) := by
    intro h
    apply pass
    apply mem_extend i (mem_cube.mp fs i)
    rwa [ite_eq_left l]
  apply (not_few a g).trans
  exact card_le_card_of_injOn i.succAbove
    (fun x u => mem_hits.mpr ((mem_hits (f:=rest i f) (i:=x)).mp u))
    Fin.succAbove_right_injective.injOn

theorem miss_size {e : ℕ} (pos : 1 ≤ e) (tp : 2 ≤ t)
    (bound : t*(2*H) ≤ e*(b-a-2*H)) :
    (miss t b H (Ico a b)).card ≤ (t+1)*((b-a)*(3*(e^2*(b-a-2*H)^t))) := by
  rw [←Nat.card_Ico a b]
  apply card_extend
  intro y u
  split
  · rename_i h
    have inc : interval (y+1) (2*H) ⊆ Ico a b :=
      Ico_subset_Ico (by have := (mem_Ico.mp u).1; omega) h
    have v := card_few inc pos tp (by rw [interval_card,Nat.card_Ico]; exact bound)
    rwa [interval_card] at v
  simp

def localHits (R c : ℕ) (f : Sample t) : Finset (Fin t) :=
  univ.filter (fun i => f i+4 ≤ c+R ∧ c+4 ≤ f i+R)

@[simp] theorem local_mem {f : Sample t} {i} :
    i∈localHits R c f ↔ f i+4 ≤ c+R ∧ c+4 ≤ f i+R := by simp [localHits]

theorem from_interval {f : Sample t} (e : 3 ≤ (hits I f).card)
    (u : ∀ i, f i∈I → f i+4 ≤ c+R ∧ c+4 ≤ f i+R) :
    3 ≤ (localHits R c f).card := by
  exact e.trans (card_le_card fun i hi => local_mem.mpr (u i (mem_hits.mp hi)))

theorem dense {f : Sample (t+1)}
    (p : 64 ≤ R) (size : 4*R ≤ M) (bnd : b=M-R) (height : H=R-10)
    (fs : f ∈ cube (t+1) (Ico R b)) (pass : f∉miss t b H (Ico R b))
    (fst : 3 ≤ (hits (interval R H) f).card) (lst : 3 ≤ (hits (interval (b-H) H) f).card)
    (lo : R ≤ c+2) (hi : c+R ≤ M+2) : 3 ≤ (localHits R c f).card := by
  by_cases left : c ≤ R+H
  · apply from_interval fst
    intro i v
    rw [interval_mem] at v
    omega
  by_cases right : b ≤ c+H
  · apply from_interval lst
    intro i v
    rw [interval_mem] at v
    omega
  let before := univ.filter (fun i => f i < c-H)
  have mem (i) : i∈before ↔ f i < c-H := by simp [before]
  by_cases haveBefore : before.Nonempty
  · obtain ⟨i,u,v⟩ := exists_max_image before f haveBefore
    have e := (mem i).mp u
    apply from_interval (after_hit fs pass i (by omega))
    intro j h
    rw [interval_mem] at h
    have notBefore : ¬ f j < c-H := fun l => (not_lt.mpr (v j ((mem j).mpr l))) h.1
    omega
  apply from_interval fst
  intro i h
  rw [interval_mem] at h
  have notBefore : ¬ f i < c-H := fun l => haveBefore ⟨i,(mem i).mpr l⟩
  omega
#print axioms TwoErasures.Census.dense
end Census
end TwoErasures
