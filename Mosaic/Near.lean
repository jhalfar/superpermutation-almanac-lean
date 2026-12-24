import Mosaic.Trio

namespace Triad.Interlace.Mosaic
noncomputable section
open scoped Classical
open Finset
open Bypass (close nextTo)

variable {s : ℕ} {I : Type} {x y z a b : Arc s 1}

abbrev Dir := Option (Color ⊕ Color)

def travel (x : Arc s 1) : Dir → Arc s 1
  | none => x
  | some (.inl c) => if h : x.live c then h.forward.choose else x
  | some (.inr c) => if h : x.live (up c) then h.reverse.choose else x

theorem travel_covers (e : nextTo x y) : ∃ j, travel x j=y := by
  rcases e with rfl|⟨c,h⟩|⟨c,h⟩
  · exact ⟨none,rfl⟩
  · refine ⟨some (.inl c),?_⟩
    rw [travel,dite_eq_left h.present.1]
    exact h.present.1.forward.choose_spec.unique h
  refine ⟨some (.inr c),?_⟩
  rw [travel,dite_eq_left h.present.2]
  have g := h.present.2.reverse.choose_spec
  exact g.once (by rw [down_up];exact h)

def within (x : Arc s 1) := univ.filter (fun z => x≠z ∧ close x z)

theorem within_small (x : Arc s 1) : (within x).card≤343 := by
  let f (p : Dir × Dir × Dir) := travel (travel (travel x p.1) p.2.1) p.2.2
  have a : within x ⊆ univ.image f := by
    intro z h
    obtain ⟨_,i,j,p,q,r⟩ := (mem_filter.mp h).2
    obtain ⟨l,rfl⟩ := travel_covers p
    obtain ⟨m,rfl⟩ := travel_covers q
    obtain ⟨n,rfl⟩ := travel_covers r
    exact mem_image.mpr ⟨(l,m,n),mem_univ _,rfl⟩
  exact (card_le_card a).trans (card_image_le.trans (by simp [Dir,Fintype.card_prod,Fintype.card_option,Fintype.card_sum,Color]))

variable (F : Faithful s 1 I)

theorem one_site (e : nextTo x y) : ∃ t : Finset I, t.card≤1 ∧ ∀ i, F.word x i≠F.word y i → i∈t := by
  rcases e with rfl|⟨c,h⟩|⟨c,h⟩
  · exact ⟨∅,by simp,fun _ d => (d rfl).elim⟩
  · obtain ⟨i,_,_,p⟩ := F.step.mpr h
    exact ⟨{i},by simp,fun j d => mem_singleton.mpr (Classical.byContradiction fun n => d (p j n))⟩
  obtain ⟨i,_,_,p⟩ := F.step.mpr h
  exact ⟨{i},by simp,fun j d => mem_singleton.mpr (Classical.byContradiction fun n => d (p j n).symm)⟩

theorem locations (e : close x z) :
    ∃ t : Finset I, t.card≤3 ∧ ∀ i, F.word x i≠F.word z i → i∈t := by
  obtain ⟨a,b,l,m,n⟩ := e
  obtain ⟨u,i,p⟩ := one_site F l
  obtain ⟨v,j,q⟩ := one_site F m
  obtain ⟨w,k,r⟩ := one_site F n
  refine ⟨u ∪ v ∪ w,?_,?_⟩
  · have := card_union_le u v
    have := card_union_le (u ∪ v) w
    omega
  intro t d
  by_cases a1 : F.word x t=F.word a t
  · by_cases a2 : F.word a t=F.word b t
    · exact mem_union_right _ (r _ fun h => d (a1.trans (a2.trans h)))
    exact mem_union_left _ (mem_union_right _ (q _ a2))
  exact mem_union_left _ (mem_union_left _ (p _ a1))

variable {u v : Layout I s}

def pair2 (x z : Arc s 1) (p : Layout I s × Layout I s) :=
  ¬clash F p.1 p.2 ∧ touched F p.1 p.2 x ∧ touched F p.1 p.2 z

theorem special_case (n : x≠z) (l : ¬clash F u v)
    {j : Spot I s} (h : ∀ k, k≠j → image F u x k=image F v y k)
    (t : touched F u v z) :
    ∃ i, F.word x i≠F.word z i ∧ (j=(i,(u i).1) ∨ (u i).1=(v i).1) := by
  by_contra! p
  obtain ⟨b,k,e⟩ := t
  have eq (i : I) (d : F.word x i≠F.word z i) : image F u x (i,(u i).1)=image F v b (i,(u i).1) := by
    obtain ⟨a,r⟩ := p i d
    rw [h _ a.symm]
    simp only [image,scatter,place,ite_eq_right r]
  apply l
  refine ⟨x,b,funext ?_⟩
  have kdiff : image F u x k≠image F u z k := by
    intro w
    have d : ∃ i, F.word x i≠F.word z i := Function.ne_iff.mp (F.word.injective.ne n)
    obtain ⟨i,d⟩ := d
    by_cases c : (i,(u i).1)=k
    · rw [←c] at w
      exact d (by simpa [image,scatter,place] using w)
    have r := (eq i d).trans (e _ c).symm
    exact d (by simpa [image,scatter,place] using r)
  rintro ⟨i,m⟩
  by_cases a : image F u x (i,m)=image F u z (i,m)
  · exact a.trans (e _ (by rintro rfl;exact kdiff a))
  have g : m=(u i).1 := by
    by_contra b
    exact a (by simp [image,scatter,place,b])
  subst m
  exact eq i (by simpa [image,scatter,place] using a)
