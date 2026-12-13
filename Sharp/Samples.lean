import Sharp.Fringe

open Finset
namespace TwoErasures

namespace Census
open Deletion

variable {M w x y j k t N R h d : ℕ}


variable {S I : Finset ℕ}

abbrev Sample (t : ℕ) := Fin t → ℕ

def cube (t : ℕ) (S : Finset ℕ) : Finset (Sample t) :=
  Fintype.piFinset (fun _ => S)

@[simp] theorem mem_cube {f : Sample t} : f ∈ cube t S ↔ ∀ i, f i ∈ S := Fintype.mem_piFinset

@[simp] theorem card_cube (t : ℕ) (S : Finset ℕ) : (cube t S).card=S.card^t := by
  simp [cube,Fintype.card_piFinset]

def put (i : Fin (t+1)) (y : ℕ) (f : Sample t) : Sample (t+1) :=
  Fin.insertNth (α:=fun _ => ℕ) i y f

def rest (i : Fin (t+1)) (f : Sample (t+1)) : Sample t := fun j => f (i.succAbove j)

theorem rebuild (i : Fin (t+1)) (f : Sample (t+1)) : put i (f i) (rest i f)=f := by
  change i.insertNth (α:=fun _ => ℕ) (f i) (i.removeNth f)=f
  rw [Fin.insertNth_removeNth,Function.update_eq_self]

def extend (S : Finset ℕ) (E : ℕ → Finset (Sample t)) : Finset (Sample (t+1)) :=
  univ.biUnion (fun i => S.biUnion (fun y => (E y).image (put i y)))

theorem mem_extend {f : Sample (t+1)} {E : ℕ → Finset (Sample t)} (i : Fin (t+1))
    (x : f i ∈ S) (y : rest i f ∈ E (f i)) : f ∈ extend S E := by
  exact mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨f i,x,mem_image.mpr ⟨_,y,rebuild i f⟩⟩⟩

theorem card_extend {B : ℕ} (S : Finset ℕ) (E : ℕ → Finset (Sample t))
    (h : ∀ y ∈ S, (E y).card ≤ B) :
    (extend S E).card ≤ (t+1)*(S.card*B) := by
  unfold extend
  apply (card_biUnion_le_card_mul _ _ (S.card*B) ?_).trans
  · simp
  intro i _
  exact card_biUnion_le_card_mul _ _ B (fun y u => card_image_le.trans (h y u))

def danger (t w : ℕ) (S : Finset ℕ) : Finset (Sample (t+1+1)) :=
  extend S (fun y => extend (avoid w y) (fun _ => cube t S))

theorem card_danger (t w : ℕ) (S : Finset ℕ) :
    (danger t w S).card ≤ (t+1+1)*(S.card*((t+1)*(20*(w+1)*S.card^t))) := by
  apply card_extend
  intro y _
  apply (card_extend _ _ (B:=S.card^t) (fun _ _ => (card_cube _ _).le)).trans
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (avoid_small w y))

theorem no_danger {f : Sample (t+1+1)} (a : f ∈ cube (t+1+1) S) (ok : f∉danger t w S)
    (i j) (ne : i≠j) : f i∉avoid w (f j) := by
  intro bad
  apply ok
  apply mem_extend j (mem_cube.mp a j)
  obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq ne
  apply mem_extend u bad
  exact mem_cube.mpr (fun x => mem_cube.mp a _)
#print axioms TwoErasures.Census.no_danger
end Census
end TwoErasures
