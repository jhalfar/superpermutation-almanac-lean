import Cluster.Count
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin

/-! A selected list of sites can be recolored with every cyclically
sorted word. Exchanging that word for another gives exact uniformity. -/
namespace Triad.Cylinder
noncomputable section
open scoped Classical
open Finset

def one {I : Type} (x y : I → Color) (i : I) := x i ≠ y i ∧ ∀ j, j≠i → x j=y j

structure Tile (s : ℕ) [NeZero s] (I C : Type) where
  ok : (I → Color) → Prop
  atSite : (I → Color) → Fin s ↪ I
  ink : (I → Color) → C
  read : ∀ x, ok x → valid (x ∘ atSite x)
  stay : ∀ x y, ok x → valid (y ∘ atSite x) →
    (∀ i, i ∉ Set.range (atSite x) → x i=y i) →
    ok y ∧ atSite y = atSite x ∧ ink y=ink x
  lock : ∀ x y i, ok x → ok y → one x y i → ink x=ink y →
    atSite x = atSite y ∧ i ∈ Set.range (atSite x)

variable {s : ℕ} [NeZero s] {I C : Type}
namespace Tile
variable (T : Tile s I C) {x y : I → Color}

def word (x : I → Color) : Tape s := x ∘ T.atSite x

def put (x : I → Color) (w : Tape s) (i : I) :=
  if h : ∃ j, T.atSite x j=i then w h.choose else x i

theorem put_at (x : I → Color) (w : Tape s) (j : Fin s) : T.put x w (T.atSite x j)=w j := by
  have b : ∃ k, T.atSite x k=T.atSite x j := ⟨j,rfl⟩
  rw [put,dite_eq_left b,(T.atSite x).injective b.choose_spec]

theorem put_off {i : I} (w : Tape s) (d : i∉Set.range (T.atSite x)) : T.put x w i=x i :=
  dite_eq_right d

theorem fixed {w : Tape s} (p : T.ok x) (q : valid w) :
    T.ok (T.put x w) ∧ T.atSite (T.put x w)=T.atSite x ∧ T.ink (T.put x w)=T.ink x := by
  have e : T.put x w ∘ T.atSite x=w := funext (T.put_at x w)
  exact T.stay _ _ p (by rw [e];exact q) (fun _ d => (T.put_off w d).symm)

theorem read_put {w : Tape s} (p : T.ok x) (q : valid w) : T.word (T.put x w)=w := by
  unfold word
  rw [(T.fixed p q).2.1]
  exact funext (T.put_at x w)

theorem restore {w : Tape s} (p : T.ok x) (q : valid w) :
    T.put (T.put x w) (T.word x)=x := by
  funext i
  by_cases d : i∈Set.range (T.atSite x)
  · obtain ⟨j,rfl⟩ := d
    nth_rw 1 [← (T.fixed p q).2.1]
    exact T.put_at _ _ _
  have u : i∉Set.range (T.atSite (T.put x w)) := by rwa [(T.fixed p q).2.1]
  rw [T.put_off _ u,T.put_off _ d]

variable [Fintype I]

def wins := univ.filter T.ok

def colors (S : Finset (Tape s)) := T.wins.filter fun x => T.word x∈S

theorem compare (S W : Finset (Tape s)) (q : W⊆rings s) :
    (T.colors S).card*W.card ≤ (T.colors W).card*S.card := by
  rw [←card_product,←card_product]
  apply card_le_card_of_injOn (fun a => (T.put a.1 a.2, T.word a.1))
  · rintro ⟨x,w⟩ a
    obtain ⟨h,l⟩ := mem_product.mp a
    obtain ⟨d,r⟩ := mem_filter.mp h
    have e := (mem_filter.mp d).2
    have t := (mem_filter.mp (q l)).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(T.fixed e t).1⟩,
      (T.read_put e t).symm ▸ l⟩,r⟩
  rintro ⟨x,w⟩ a ⟨y,v⟩ b z
  obtain ⟨l,u⟩ := mem_product.mp a
  obtain ⟨m,r⟩ := mem_product.mp b
  have g := (mem_filter.mp (mem_filter.mp l).1).2
  have h := (mem_filter.mp (mem_filter.mp m).1).2
  have e := (mem_filter.mp (q u)).2
  have f := (mem_filter.mp (q r)).2
  obtain ⟨c,d⟩ : T.put x w=T.put y v ∧ T.word x=T.word y := Prod.mk.inj z
  exact Prod.ext (by rw [←T.restore g e,c,d,T.restore h f])
    ((T.read_put g e).symm.trans ((congrArg T.word c).trans (T.read_put h f)))

theorem palette : T.colors (rings s)=T.wins := by
  apply filter_true_of_mem
  intro x a
  exact mem_filter.mpr ⟨mem_univ _,T.read x (mem_filter.mp a).2⟩

theorem uniform (S : Finset (Tape s)) (p : S⊆rings s) :
    (T.colors S).card*(rings s).card = T.wins.card*S.card := by
  have a := T.compare S (rings s) (by exact subset_rfl)
  have b := T.compare (rings s) S p
  rw [palette] at a b
  exact le_antisymm a b

def loss (c : Color) := univ.filter (fun x => ¬(T.ok x ∧ good (T.word x) c))

def lost := univ.filter (fun x => ¬T.ok x)

theorem split_loss (c : Color) : (T.loss c).card ≤ T.lost.card + (T.colors (misses s c)).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro x e
  have n := (mem_filter.mp e).2
  by_cases a : T.ok x
  · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,a⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,T.read _ a⟩,fun h => n ⟨a,h⟩⟩⟩))
  exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,a⟩))

theorem credit : T.wins.card + T.lost.card = 3^(Fintype.card I) := by
  rw [wins,lost,card_filter_add_card_filter_not,card_univ,Fintype.card_fun,Fintype.card_fin]

theorem rare (c : Color) :
    (T.colors (misses s c)).card * s ≤ 9216 * T.wins.card := by
  have a := T.uniform (misses s c) (filter_subset _ _)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (NeZero.pos s) (n:=2))
  calc
    _ = (T.colors (misses s c)).card * s^3 := by ring
    _ ≤ (T.colors (misses s c)).card * (512*(rings s).card) :=
      Nat.mul_le_mul_left _ (lower s)
    _ = 512*(T.wins.card*(misses s c).card) := by rw [←a];ring
    _ ≤ 512*(T.wins.card*(18*s^2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (few _ _))
    _ = _ := by ring

end Tile
end
end Triad.Cylinder
