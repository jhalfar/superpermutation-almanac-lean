import Interlace.Seed
import Interlace.Decode

/-! Independent child encodings share the sum of their labels. One
additional ternary digit carries the parity of the bridge offsets. -/
namespace Triad.Interlace
noncomputable section
open scoped Classical
variable {s a b L : ℕ} {I B C : Type} {c : Color}

def paste (x y : I → Color) : I ⊕ I → Color := Sum.elim x y

theorem same_paste {x y u v : I → Color} (p : paste x y=paste u v) : x=u ∧ y=v :=
  ⟨funext fun i => congrFun p (.inl i), funext fun i => congrFun p (.inr i)⟩

theorem paste_step {x y u v : I → Color} :
    Turn (paste x y) c (paste u v) ↔ (Turn x c u ∧ y=v) ∨ (x=u ∧ Turn y c v) := by
  constructor
  · rintro ⟨i,p,q,h⟩
    rcases i with i|i
    · exact .inl ⟨⟨i,p,q,fun j n => h (.inl j) (by simpa)⟩,funext fun j => h (.inr j) (by simp)⟩
    exact .inr ⟨funext fun j => h (.inl j) (by simp),⟨i,p,q,fun j n => h (.inr j) (by simpa)⟩⟩
  rintro (⟨⟨i,p,q,h⟩,rfl⟩|⟨rfl,⟨i,p,q,h⟩⟩)
  · refine ⟨.inl i,p,q,?_⟩
    rintro (j|j) n
    · exact h j (by simpa using n)
    rfl
  refine ⟨.inr i,p,q,?_⟩
  rintro (j|j) n
  · rfl
  exact h j (by simpa using n)

namespace Pack
variable (P : Pack s a I B C)

abbrev Keys (B : Type) (s b : ℕ) := (B × B) × Offset s b

def encode (z : Keys B s b × Parent s a b) :=
  paste (P.put (z.1.1.1,cutL z.1.2 z.2)) (P.put (z.1.1.2,cutR z.1.2 z.2))

theorem encode_inj (even : (4:ℤ) ∣ s) :
    Function.Injective (P.encode (b:=b)) := by
  rintro ⟨⟨⟨i,j⟩,d⟩,z⟩ ⟨⟨⟨p,q⟩,u⟩,v⟩ h
  obtain ⟨f,g⟩ := same_paste h
  have e : (i,cutL d z)=(p,cutL u v) := P.put.injective f
  have t : (j,cutR d z)=(q,cutR u v) := P.put.injective g
  obtain ⟨rfl,k⟩ := Prod.mk.inj e
  obtain ⟨rfl,l⟩ := Prod.mk.inj t
  have a : children (d,z)=children (u,v) := Prod.ext k l
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (children_inj even a)
  rfl

theorem write_pair {z v : Parent s a b} (r : Keys B s b) (p : z.forward c v) :
    Turn (P.encode (r,z)) c (P.encode (r,v)) := by
  apply paste_step.mpr
  rcases interleave r.2 p with ⟨h,f⟩|⟨f,h⟩
  · exact .inl ⟨P.write h,congrArg (fun y => P.put (r.1.2,y)) f⟩
  exact .inr ⟨congrArg (fun x => P.put (r.1.1,x)) f,P.write h⟩

variable [AddCommGroup C]

def stamp (r : Keys B s b) : C × Color :=
  (P.ink r.1.1 + P.ink r.1.2,⟨(parity r.2).val,by omega⟩)

theorem read_pair {r t : Keys B s b} {z v : Parent s a b} (even : (4:ℤ) ∣ s)
    (e : P.stamp r=P.stamp t) (p : Turn (P.encode (r,z)) c (P.encode (t,v))) :
    r=t ∧ z.forward c v := by
  obtain ⟨h,d⟩ := Prod.mk.inj e
  have y : parity r.2=parity t.2 := Fin.ext (congrArg (@Fin.val 3) d)
  have f : r.1=t.1 ∧ PairStep (children (r.2,z)) c (children (t.2,v)) := by
    rcases paste_step.mp p with ⟨l,u⟩|⟨u,l⟩
    · obtain ⟨a,g⟩ := Prod.mk.inj (P.put.injective u)
      rw [a] at h
      obtain ⟨m,n⟩ := P.read (add_right_cancel h) l
      exact ⟨Prod.ext m a,.inl ⟨n,g⟩⟩
    obtain ⟨a,g⟩ := Prod.mk.inj (P.put.injective u)
    rw [a] at h
    obtain ⟨m,n⟩ := P.read (add_left_cancel h) l
    exact ⟨Prod.ext a m,.inr ⟨g,n⟩⟩
  obtain ⟨g,k⟩ := decode even f.2 y
  exact ⟨Prod.ext f.1 g,k⟩

def fuse (b : ℕ) (even : (4:ℤ) ∣ s) :
    Pack (2*s) (2*(a+b)) (I ⊕ I) (Keys B s b) (C × Color) where
  put := ⟨_,P.encode_inj even⟩
  ink := P.stamp
  write := fun h => P.write_pair _ h
  read := fun e h => P.read_pair even e h

end Pack
end
end Triad.Interlace
