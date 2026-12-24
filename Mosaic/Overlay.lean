import Mosaic.Stencil

namespace Triad.Interlace
noncomputable section
open scoped Classical
open Finset
open Triad.Cylinder.Tile

namespace Pack
variable {s a L r : ℕ} [NeZero r] {I B C : Type} [Fintype I] {c : Color}
variable (P : Pack s a I B C) (D : B → Finset (Arc s a))

def spill (f : P.Batch r) := (digits f).2

theorem separated
    (secure : ∀ {i j : B} {x y : Arc s a} {c : Color}, x ∉ D i →
      Turn (P.put (i,x)) c (P.put (j,y)) → i=j)
    {f g : P.Batch r} {z v : Arc s a}
    (clean : z ∉ D f.val.1.2) (u : P.spill f=P.spill g)
    (p : Turn (writeAt (f,z)) c (writeAt (g,v))) : f=g := by
  obtain ⟨⟨j,k⟩,l,t,h⟩ := p
  unfold spill digits at u
  obtain ⟨d,w⟩ := Prod.mk.inj u
  have away (i : Fin r) (n : i≠j) : sheet (writeAt (f,z)) i=sheet (writeAt (g,v)) i :=
    funext fun a => h (i,a) fun q => n (congrArg Prod.fst q)
  have a : flagsAt f=flagsAt g := by
    have same (i : Fin r) (n : i≠j) : flagsAt f i=flagsAt g i := by
      rw [←mask f z,←mask g v,active,active,away i n]
    funext i
    by_cases q : i=j
    · subst i
      exact propext (flag_eq _ _ (single d (fun i n => congrArg indicator (same i n))))
    exact same i q
  have eq : f.val.1.1=g.val.1.1 := by rw [←choose f z,←choose g v,mask,mask,a]
  have jk : j=f.val.1.1 := by
    by_contra n
    have m : j≠g.val.1.1 := eq ▸ n
    have q : ∑ i, f.val.2 j i=∑ i, g.val.2 j i := by
      apply single w
      intro i nj
      by_cases ni : i=f.val.1.1
      · rw [ni,f.property.1,eq,g.property.1]
      rw [←off_target f z ni,←off_target g v (show i≠g.val.1.1 from eq ▸ ni),away i nj]
    have b : f.val.2 j k=g.val.2 j k := by
      apply single q
      intro i ni
      rw [←off_target f z n,←off_target g v m]
      exact h (j,i) fun u => ni (congrArg Prod.snd u)
    rw [←off_target f z n,←off_target g v m] at b
    change writeAt (f,z) (j,k)=writeAt (g,v) (j,k) at b
    rw [l,t] at b
    exact up_ne _ b.symm
  have y := raw_match (z:=z) (v:=v) eq (jk ▸ away)
  have changeOn : Turn (sheet (writeAt (f,z)) j) c (sheet (writeAt (g,v)) j) :=
    ⟨k,l,t,fun i ni => h (j,i) fun u => ni (congrArg Prod.snd u)⟩
  rw [jk,on_target,eq,on_target] at changeOn
  have b := secure clean changeOn
  exact Subtype.ext (Prod.ext (Prod.ext eq b) y)

def overlay
    (few : ∀ b, (D b).card * 3 * s * L ≤ Fintype.card (Arc s a))
    (secure : ∀ {i j : B} {x y : Arc s a} {c : Color}, x ∉ D i →
      Turn (P.put (i,x)) c (P.put (j,y)) → i=j) :
    Stencil L (P.series r) where
  paint := P.spill
  dirt := fun f => D f.val.1.2
  small := fun f => few f.val.1.2
  guarded := P.separated D secure

end Pack
end
end Triad.Interlace

namespace Triad.Interlace
noncomputable section
open scoped Classical
open Finset
open Mosaic
variable {s a L h k r m : ℕ} {I B C : Type}

namespace Stencil
variable [Fintype I] [Fintype B] {P : Pack s a I B C} (S : Stencil L P)

theorem precise (g : 3*a+L=s) (l : 0 < L) (u : L*2 ≤ 2^m) (p : P.dense m)
    {z : ℕ} (cost : 7*z ≤ 50*L) (c : Color) :
    (S.lost c).card*z ≤ 25*3^(Fintype.card I) := by
  let T := 3^(Fintype.card I)
  have f : P.lost.card*(L*2) ≤ T := (Nat.mul_le_mul_left _ u).trans p
  have v : Fintype.card B*Fintype.card (Arc s a)≤T := (Nat.le_add_left _ _).trans P.total.le
  have w : (S.lost c).card * (L*2) ≤ 7*T := by
    have d := S.estimate g c
    rw [mul_left_comm _ 3] at d
    rw [←mul_assoc] at f ⊢
    omega
  apply Nat.le_of_mul_le_mul_right _ (show 0<L*2 by omega)
  calc
    _ = (S.lost c).card*(L*2)*z := by ring
    _ ≤ 7*T*z := Nat.mul_le_mul_right _ w
    _ = T*(7*z) := by ring
    _ ≤ T*(50*L) := Nat.mul_le_mul_left _ cost
    _ = _ := by unfold T;ring

end Stencil
end
end Triad.Interlace
