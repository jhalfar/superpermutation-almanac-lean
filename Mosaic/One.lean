import Interlace.Density

/- A single faithful embedding doubles without any loss of width. -/
namespace Triad.Interlace.Mosaic
noncomputable section
open scoped Classical
open Finset
variable {s a h : ℕ} {I B C : Type}

def single (s a : ℕ) :=
  ∃ (I B C : Type) (_ : Fintype I) (_ : AddCommGroup C) (_ : Pack s a I B C),
    Fintype.card I = s ∧ Nonempty B

theorem single_double (p : single s a) (e : (4:ℤ) ∣ s) (h : 4 ≤ s) :
    single (2*s) (2*a) := by
  obtain ⟨I,B,C,f,o,P,i,⟨b⟩⟩ := p
  refine ⟨I ⊕ I,Pack.Keys B s 0,C × Color,inferInstance,inferInstance,P.fuse 0 e,?_,?_⟩
  · rw [Fintype.card_sum,i,two_mul]
  exact ⟨((b,b),⟨0,by omega⟩,.inl (0,0))⟩

theorem singles (h : ℕ) : single (4*2^h) (2^h) := by
  induction h
  · exact ⟨Fin 4,Unit,Fin 1,inferInstance,inferInstance,Seed.base,Fintype.card_fin _,⟨()⟩⟩
  rename_i h ih
  rw [pow_succ',show 4*(2*2^h)=2*(4*2^h) by ring]
  apply single_double ih
  · rw [Nat.cast_mul,Nat.cast_ofNat]
    exact dvd_mul_right _ _
  have : 0 < 2^h := by positivity
  omega

structure Faithful (s a : ℕ) (I : Type) where
  word : Arc s a ↪ (I → Color)
  step : ∀ {x y : Arc s a} {c : Color}, Turn (word x) c (word y) ↔ x.forward c y

theorem literal (p : single s a) :
    ∃ (I : Type) (_ : Fintype I) (_ : Faithful s a I), Fintype.card I = s := by
  obtain ⟨I,B,C,f,o,P,i,⟨b⟩⟩ := p
  let e : Arc s a ↪ (I → Color) :=
    ⟨fun x => P.put (b,x),fun _ _ h => (Prod.mk.inj (P.put.injective h)).2⟩
  refine ⟨I,f,⟨e,?_⟩,i⟩
  intro x y c
  exact ⟨fun p => (P.read (i:=b) (j:=b) (x:=x) (y:=y) rfl p).2,fun p => P.write p⟩

end
end Triad.Interlace.Mosaic
