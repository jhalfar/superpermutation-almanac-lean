import Interlace.Loss

/-! Relabeling sites and checksums does not increase the missing mass. -/
namespace Triad.Interlace
noncomputable section
open scoped Classical
variable {s a t : ℕ} {I B C D : Type}

namespace Pack
variable (P : Pack s a I B C) (f : Fin t ≃ I) (g : C ≃ D)

def place : Pack s a (Fin t) B D := by
  let m : B × Arc s a ↪ Tape t := ⟨fun z => P.put z ∘ f,by
    intro x y e
    apply P.put.injective
    funext j
    simpa using congrFun e (f.symm j)⟩
  refine ⟨m,g ∘ P.ink,?_,?_⟩
  · intro i x c y p
    obtain ⟨j,u,v,r⟩ := P.write (i:=i) p
    refine ⟨f.symm j,?_,?_,fun k h => r (f k) (fun d => h (f.eq_symm_apply.mpr d))⟩
    · show P.put (i,x) (f (f.symm j)) = c
      simpa using u
    show P.put (i,y) (f (f.symm j)) = up c
    simpa using v
  intro i j x c y p e
  apply P.read (g.injective p)
  obtain ⟨k,u,v,r⟩ := e
  refine ⟨f k,u,v,?_⟩
  intro l d
  have b := r (f.symm l) (fun h => d (f.symm_apply_eq.mp h))
  change P.put (i,x) (f (f.symm l))=P.put (j,y) (f (f.symm l)) at b
  simpa using b

theorem loss_le [Fintype I] (c : Color) :
    ((P.place f g).loss c).card ≤ (P.loss c).card := by
  apply Finset.card_le_card_of_injOn (fun w => w ∘ f.symm)
  · intro w q
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rintro ⟨b,x,e,m⟩
    apply (Finset.mem_filter.mp q).2
    refine ⟨b,x,?_,m⟩
    funext j
    change P.put (b,x) (f j)=w j
    simpa using congrFun e (f j)
  intro w _ v _ h
  funext j
  simpa using congrFun h (f j)

end Pack
end
end Triad.Interlace
