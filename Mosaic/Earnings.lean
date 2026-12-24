import Mosaic.Stencil
import Mosaic.Touches
import Mosaic.Toll

/- Keep the disjoint copies with few exposed configurations. -/
namespace Triad.Interlace.Mosaic
noncomputable section
open scoped Classical
open Finset
variable {s a L : ℕ} {I : Type} [Fintype I] (F : Faithful s a I)

def fare (L : ℕ) (u v : Layout I s) :=
  (if clash F u v then 2 * Fintype.card (Arc s a) else 0) +
  (faces F u v).card * (3 * s * L)

theorem fare_sum (L : ℕ) :
    (∑ u, ∑ v, fare F L u v) =
    edges (clash F) * (2 * Fintype.card (Arc s a)) + hits F * (3 * s * L) := by
  simp only [fare,sum_add_distrib,edges,hits,sum_mul]
  congr 1
  apply sum_congr rfl
  intro u _
  rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id]
  rfl

theorem fare_budget (L : ℕ) (l : Fintype.card I=s) (g : 16 ∣ s) :
    (∑ u, ∑ v, fare F L u v) * 3^(s*s) ≤
      (Fintype.card (Arc s a))^2 * (32*(Fintype.card (Layout I s))^2) *
      (2*Fintype.card (Arc s a) + s*s*(3*3)*(3*s*L)) := by
  rw [fare_sum,add_mul,mul_add,← mul_assoc _ (s*s*(3*3)),Nat.mul_right_comm (edges _),
    Nat.mul_right_comm (hits F)]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (normalized F l g))
    (Nat.mul_le_mul_right _ (normalized_hits F l g))

theorem draft (L : ℕ) (l : Fintype.card I=s) (g : 16 ∣ s) (q : 0 < s)
    (h : 0 < Fintype.card (Arc s a)) :
    ∃ t : Finset (Layout I s),
      (∀ u ∈ t, ∑ v ∈ t.erase u, fare F L u v ≤ Fintype.card (Arc s a)) ∧
      3^(s*s) ≤ 256 * (2*Fintype.card (Arc s a) + s*s*(3*3)*(3*s*L)) *
        (t.card * Fintype.card (Arc s a)) := by
  have pos : 0 < Toll.total (fare F L) := by
    rw [Toll.doubled, fare_sum]
    exact Nat.mul_pos (by decide) (Nat.add_pos_left
      (Nat.mul_pos (nonzero F q h) (Nat.mul_pos (by decide) h)) _)
  have diag (x : Layout I s) : Fintype.card (Arc s a) ≤ fare F L x x := by
    obtain ⟨y⟩ := Fintype.card_pos_iff.mp h
    rw [fare,ite_eq_left (show clash F x x from ⟨y,y,rfl⟩)]
    omega
  obtain ⟨t,a1,a2⟩ := Toll.pick (fare F L) _ diag pos
  refine ⟨t,?_,?_⟩
  · intro u e
    convert a1 u e using 2
    exact congrArg (fun s => @erase (Layout I _) s t u) (Subsingleton.elim _ _)
  let V := Fintype.card (Layout I s)
  let N := Fintype.card (Arc s a)
  have z : 0 < N*V^2 := by
    unfold V N
    rw [volume l]
    positivity
  apply Nat.le_of_mul_le_mul_left _ z
  calc
    _ ≤ 8 * (∑ u, ∑ v, fare F L u v) * t.card * 3^(s*s) := Nat.mul_le_mul_right _ a2
    _ = 8 * t.card * ((∑ u, ∑ v, fare F L u v)*3^(s*s)) := by ring
    _ ≤ 8 * t.card * (N^2*(32*V^2)*(2*N+s*s*(3*3)*(3*s*L))) :=
      Nat.mul_le_mul_left _ (fare_budget F L l g)
    _ = _ := by unfold V N;ring

variable {t : Finset (Layout I s)}

def viable (L : ℕ) (t : Finset (Layout I s)) :=
  ∀ u ∈ t, ∑ v ∈ t.erase u, fare F L u v ≤ Fintype.card (Arc s a)

theorem no_clash (h : viable F L t) (p : 0 < Fintype.card (Arc s a)) :
    independent (clash F) t := by
  intro u hu v hv e
  by_contra g
  have b := (single_le_sum (f:=fare F L u) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨Ne.symm g,hv⟩)).trans (h u hu)
  rw [fare,ite_eq_left e] at b
  omega

def marks (u : ↥t) := (t.erase u.1).biUnion (faces F u.1)

theorem marks_small (h : viable F L t) (u : ↥t) :
    (marks F u).card * 3 * s * L ≤ Fintype.card (Arc s a) := by
  rw [mul_assoc, mul_assoc, ←mul_assoc 3 s L]
  apply le_trans _ (h u.1 u.2)
  apply (Nat.mul_le_mul_right _ (card_biUnion_le (s:=t.erase u.1) (t:=faces F u.1))).trans
  rw [sum_mul]
  exact sum_le_sum fun _ _ => Nat.le_add_left _ _

theorem untouched {u v : ↥t} {x y : Arc s a} {c : Color}
    (clean : x ∉ marks F u) (p : Turn (image F u.1 x) c (image F v.1 y)) : u=v := by
  by_contra g
  obtain ⟨j,_,_,e⟩ := p
  apply clean
  exact mem_biUnion.mpr ⟨v.val,mem_erase.mpr ⟨fun h => g (Subtype.ext h.symm),v.2⟩,
    mem_filter.mpr ⟨mem_univ _,y,j,e⟩⟩

theorem choose_pack (h : viable F L t) (p : 0 < Fintype.card (Arc s a)) :
    ∃ (P : Pack s a (I × Fin s) t (t → Color)), P.Short (Fintype.card I) ∧
      (∀ {u v : ↥t} {x y : Arc s a} {c : Color}, x ∉ marks F u →
        Turn (P.put (u,x)) c (P.put (v,y)) → u=v) := by
  let code (b : ↥t) (d : ↥t) : Color := if b=d then 1 else 0
  refine ⟨⟨embedding F (no_clash F h p),code,?_,?_⟩,?_,?_⟩
  · intro i x c y f
    exact expose i.1 (F.step.mpr f)
  · intro i j x c y e b
    have d : i=j := by
      by_contra g
      have z := congrFun e j
      simp only [code,g,ite_false,ite_true] at z
      exact (by decide : (0:Color)≠1) z
    subst j
    exact ⟨rfl,F.step.mp (reflect_turn i.1 b)⟩
  · refine ⟨fun b => univ.image (fun i => (i,(b.val i).1)),fun b =>
      card_image_le.trans (card_univ.le),?_⟩
    rintro b x y ⟨i,j⟩ ne
    apply mem_image.mpr
    refine ⟨i,mem_univ i,Prod.ext rfl ?_⟩
    by_contra e
    change image F b.val x (i,j) ≠ image F b.val y (i,j) at ne
    exact ne (by simp [image,scatter,place,Ne.symm e])
  · intro u v x y c d e
    exact untouched F d e

end
end Triad.Interlace.Mosaic
