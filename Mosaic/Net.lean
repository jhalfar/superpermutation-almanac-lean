import Mosaic.Charge

namespace Triad.Interlace.Mosaic.Lottery
noncomputable section
open scoped Classical
open Finset
variable {s : ℕ} {I J : Type} [Fintype J] (F : Faithful s 1 I)
  (p : J → Layout I s)

abbrev Group := ↥(safe F p)

def inject : Group F p × Arc s 1 ↪ (I × Fin s → Color) where
  toFun := fun z => image F (p z.1.val) z.2
  inj' := by
    rintro ⟨u,x⟩ ⟨v,y⟩ e
    have d : u=v := by
      by_contra g
      apply (mem_filter.mp u.2).2 v.1 (fun t => g (Subtype.ext t.symm))
      exact ⟨x,y,e⟩
    subst v
    exact Prod.ext rfl (F.word.injective (scatter_inj (p u.1) e))

def pack : Pack s 1 (I × Fin s) (Group F p) (Group F p → Color) := by
  let code (b d : Group F p) : Color := if b=d then 1 else 0
  refine ⟨inject F p,code,?_,?_⟩
  · intro i x c y f
    exact expose (p i.1) (F.step.mpr f)
  · intro i j x c y e b
    have d : i=j := by
      by_contra g
      have z := congrFun e j
      simp only [code,g,ite_false,ite_true] at z
      exact (by decide : (0:Color)≠1) z
    subst j
    exact ⟨rfl,F.step.mp (reflect_turn (p i.1) b)⟩

theorem short [Fintype I] (l : Fintype.card I = s) : (pack F p).Short s := by
  refine ⟨fun b => univ.image (fun i => (i,(p b.val i).1)),fun b =>
    card_image_le.trans (card_univ.le.trans l.le),?_⟩
  rintro b x y ⟨i,j⟩ ne
  apply mem_image.mpr
  refine ⟨i,mem_univ i,Prod.ext rfl ?_⟩
  by_contra e
  change image F (p b.val) x (i,j) ≠ image F (p b.val) y (i,j) at ne
  exact ne (by simp [image,scatter,place,Ne.symm e])

def net : Bypass.Layout (pack F p) := by
  refine ⟨fun i => paint F p i.val,fun i => stain F p i.val,?_,?_⟩
  · intro i j x c y h u
    obtain ⟨k,_,_,e⟩ := u
    constructor
    · exact mem_filter.mpr ⟨mem_univ _,j.1,fun t => h (Subtype.ext t.symm),y,k,e⟩
    · exact mem_filter.mpr ⟨mem_univ _,i.1,fun t => h (Subtype.ext t),x,k,fun v q => (e v q).symm⟩
  · intro i x y a b d e
    by_contra q
    exact b (mem_filter.mpr ⟨a,y,mem_filter.mpr ⟨mem_univ _,q,e⟩,d⟩)

theorem net_cost :
    (net F p).debt = ∑ i ∈ safe F p, expense F p i := by
  have t := sum_attach (safe F p) (expense F p)
  rw [← t]
  simp only [expense, sum_add_distrib, ← mul_sum]
  rfl

def ample (U : Type) [Fintype U] (s M L : ℕ) :=
  ∃ A : Bypass.Chart (U ⊕ Bypass.Pad) (s+9),
    M * Fintype.card (Arc s 1) ≤ 2 * Fintype.card A.hits ∧
    ∀ c, Fintype.card (A.bad c)*L ≤ 3*Fintype.card A.hits

theorem abstract_limits {B C T : Type} [Fintype B] [Fintype T]
    {P : Pack s 1 T B C} (R : Bypass.Layout P) (sh : P.Short s)
    {M L : ℕ} (size : 3*1+L=s)
    (b : M*Fintype.card (Arc s 1)+2*R.debt ≤ 2*(Fintype.card B*Fintype.card (Arc s 1))) :
    ample T s M L := by
  have wide : 3≤s := by omega
  have e : R.debt ≤ Fintype.card B*Fintype.card (Arc s 1) := by omega
  exact ⟨R.chart sh,R.margin sh wide b,fun c => R.local_loss sh size c e⟩

theorem net_bound [Fintype I]
    (h : 2 * (toll2 (charge2 F) p + toll3 (charge3 F) p) ≤
      Fintype.card J * Fintype.card (Arc s 1)) :
    Fintype.card J * Fintype.card (Arc s 1) + 2 * (net F p).debt ≤
    2 * (Fintype.card (Group F p) * Fintype.card (Arc s 1)) := by
  rw [net_cost, Fintype.card_coe]
  exact budget F p h

theorem limits [Fintype I] (l : Fintype.card I = s) {L : ℕ} (size : 3*1+L=s)
    (h : 2 * (toll2 (charge2 F) p + toll3 (charge3 F) p) ≤
      Fintype.card J * Fintype.card (Arc s 1)) :
    ample (I × Fin s) s (Fintype.card J) L := by
  exact abstract_limits (net F p) (short F p l) size (net_bound F p h)

end
end Triad.Interlace.Mosaic.Lottery
