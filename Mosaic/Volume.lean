import Mosaic.Embed
import Mosaic.Amplify

namespace Triad.Interlace.Bypass
noncomputable section
open scoped Classical
open Finset
namespace Chart
variable {m r t : ℕ} [NeZero r] {I : Type} [Fintype I] (A : Chart I m)

abbrev hits := {w : I → Color // A.hit w}
abbrev zeroes := {w : I → Color // ¬ A.hit w}
abbrev bad (c : Color) := {w : I → Color // A.hit w ∧ ¬ A.acts w c}
abbrev noneAt (r : ℕ) [NeZero r] := {x : Roll r I // ¬ A.ok x}
abbrev missed (r : ℕ) [NeZero r] (c : Color) := {x : Roll r I // A.ok x ∧ ¬ A.lit x c}

theorem middle_bad (c : Color) :
    Fintype.card (A.missed r c)*Fintype.card A.hits ≤ Fintype.card (Roll r I)*Fintype.card (A.bad c) := by
  let f : A.missed r c × A.hits → Roll r I × A.bad c :=
    fun p => (A.replace p.1.val p.2.val,⟨A.middle p.1.val,p.1.property⟩)
  have g : Function.Injective f := by
    rintro ⟨⟨x,a⟩,⟨v,h⟩⟩ ⟨⟨y,b⟩,⟨w,k⟩⟩ p
    have e : A.replace x v=A.replace y w := congrArg Prod.fst p
    have d : A.middle x=A.middle y := congrArg (fun z => z.2.val) p
    have u := A.undo a.1 h
    rw [e,d,A.undo b.1 k] at u
    have t := A.read a.1 h
    rw [e,A.read b.1 k] at t
    subst y w
    rfl
  simpa only [Fintype.card_prod] using Fintype.card_le_of_injective f g

theorem none_le : Fintype.card (A.noneAt r) ≤ Fintype.card A.zeroes ^ r := by
  let f : A.noneAt r → Fin r → A.zeroes :=
    fun p j => ⟨Cylinder.Tile.sheet p.val j,fun h => p.property (A.ok_iff.mpr ⟨j,h⟩)⟩
  have g : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    funext j
    exact congrFun (congrArg Subtype.val (congrFun e j.1)) j.2
  simpa only [Fintype.card_fun,Fintype.card_fin] using Fintype.card_le_of_injective f g

theorem total : Fintype.card A.zeroes + Fintype.card A.hits = 3 ^ Fintype.card I := by
  rw [Nat.add_comm]
  simpa only [zeroes,hits,Fintype.card_subtype,card_univ,Fintype.card_fun,Color,
    Fintype.card_fin] using card_filter_add_card_filter_not (s:=univ) A.hit

theorem repeated {k q : ℕ} [NeZero (k*q)] (g : 0<k)
    (d : 3 ^ Fintype.card I ≤ k * Fintype.card A.hits) :
    Fintype.card (A.noneAt (k*q))*2^q ≤ Fintype.card (Roll (k*q) I) := by
  have v := Nat.pow_le_pow_left (Mosaic.decay g A.total d) q
  rw [mul_pow,← pow_mul,← pow_mul] at v
  unfold Roll
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.mul_comm (k*q),pow_mul]
  exact (Nat.mul_le_mul_right _ A.none_le).trans v

theorem lost_le (f : Fin t ≃ Fin r × I) (c : Color) :
    (A.lost f c).card ≤ Fintype.card (A.missed r c)+Fintype.card (A.noneAt r) := by
  let g (x : {x // x ∈ A.lost f c}) : A.missed r c ⊕ A.noneAt r :=
    if h : A.ok (castTape f x.val) then .inl ⟨_,h,(mem_filter.mp x.property).2⟩ else .inr ⟨_,h⟩
  let u : A.missed r c ⊕ A.noneAt r → Roll r I := Sum.elim Subtype.val Subtype.val
  have rflg (x : {x // x ∈ A.lost f c}) : u (g x)=castTape f x.val := by
    unfold g
    split <;> rfl
  have inj : Function.Injective g := by
    intro x y e
    have d := congrArg u e
    rw [rflg,rflg] at d
    exact Subtype.ext (cast_inj f d)
  simpa only [Fintype.card_coe,Fintype.card_sum] using Fintype.card_le_of_injective g inj

theorem few {L : ℕ} (a : 0 < Fintype.card A.hits) (c : Color)
    (b : Fintype.card (A.bad c)*L ≤ 3*Fintype.card A.hits) :
    Fintype.card (A.missed r c)*L ≤ 3 * Fintype.card (Roll r I) := by
  apply Nat.le_of_mul_le_mul_right _ a
  calc
    _ = Fintype.card (A.missed r c)*Fintype.card A.hits*L := by ring
    _ ≤ Fintype.card (Roll r I)*Fintype.card (A.bad c)*L :=
      Nat.mul_le_mul_right _ (A.middle_bad c)
    _ = Fintype.card (Roll r I)*(Fintype.card (A.bad c)*L) := by ring
    _ ≤ Fintype.card (Roll r I)*(3*Fintype.card A.hits) :=
      Nat.mul_le_mul_left _ b
    _ = _ := by ring

theorem precise {k q L z : ℕ} [NeZero (k*q)] (f : Fin t ≃ Fin (k*q) × I)
    (pos : 0<k) (u : L*2 ≤ 2^q) (l : 0<L) (cost : 7*z ≤ 400*L)
    (d : 3 ^ Fintype.card I ≤ k * Fintype.card A.hits) (c : Color)
    (b : Fintype.card (A.bad c)*L ≤ 3*Fintype.card A.hits) :
    (A.lost f c).card*z ≤ 200*3^t := by
  let T := Fintype.card (Roll (k*q) I)
  have size : T=3^t := by
    have e := Fintype.card_congr f.symm
    rw [Fintype.card_fin] at e
    unfold T Roll
    rw [Fintype.card_fun,e]
    rfl
  have a : 0 < Fintype.card A.hits := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at d
    exact (Nat.not_lt.mpr d) (pow_pos (by decide) _)
  have p := A.lost_le f c
  have y : Fintype.card (A.noneAt (k*q)) * (L*2) ≤ T :=
    (Nat.mul_le_mul_left _ u).trans (A.repeated pos d)
  have h := A.few (r:=k*q) a c b
  have w : (A.lost f c).card*(L*2) ≤ 7*T := by
    have t1 := Nat.mul_le_mul_right L p
    rw [add_mul] at t1
    rw [←mul_assoc] at y ⊢
    unfold T at *
    omega
  apply Nat.le_of_mul_le_mul_right _ (show 0<L*2 by omega)
  calc
    _ = (A.lost f c).card*(L*2)*z := by ring
    _ ≤ 7*T*z := Nat.mul_le_mul_right _ w
    _ = T*(7*z) := by ring
    _ ≤ T*(400*L) := Nat.mul_le_mul_left _ cost
    _ = _ := by rw [size];ring

end Chart
end
end Triad.Interlace.Bypass
