import Interlace.Arc
import Mathlib.Algebra.Group.Fin.Basic

/-! Interleave two unit movements at a time. The three offsets
are shared by the two children with opposite signs. -/
namespace Triad.Interlace
noncomputable section
open scoped Classical
variable {s a b L : ℕ} {c : Color}

abbrev Sector (b : ℕ) :=
  Fin (b+1) × Fin (b+1) ⊕ Fin b × Fin (b+1) ⊕ Fin b × Fin b

abbrev Offset (s b : ℕ) := Fin (s/2) × Sector b
abbrev Parent (s a b : ℕ) := Arc (2*s) (2*(a+b))

def vec : Sector b → ℕ × ℕ × ℕ
  | .inl x => (0,x.1.val,x.2.val)
  | .inr (.inl x) => (x.1.val+1,0,x.2.val)
  | .inr (.inr x) => (x.1.val+1,x.2.val+1,0)

def axis (x : Sector b) (i : Color) :=
  if i=0 then (vec x).1 else if i=1 then (vec x).2.1 else (vec x).2.2

def shift (d : Offset s b) (i : Color) : ℤ := (d.1.val:ℤ)+axis d.2 i

theorem sector_inj : Function.Injective (vec (b:=b)) := by
  rintro (⟨a,p⟩|⟨a,p⟩|⟨a,p⟩) (⟨c,q⟩|⟨c,q⟩|⟨c,q⟩) <;> simp [vec] <;> omega

theorem has_origin (d : Offset s b) : ∃ i, shift d i = (d.1.val:ℤ) := by
  obtain ⟨x,y⟩ := d
  rcases y with y|y|y
  · exact ⟨0,by simp [shift,axis,vec]⟩
  · exact ⟨1,by simp [shift,axis,vec]⟩
  exact ⟨2,by simp [shift,axis,vec]⟩

theorem axis_le (x : Sector b) (i : Color) : axis x i ≤ b := by
  rcases x with x|x|x <;> unfold axis <;> split_ifs <;> simp only [vec] <;> omega

def first (p m : ℤ) := (p+1)/2 + m
def second (p m : ℤ) := p/2 - m
def side (f : ℤ → ℤ → ℤ) (p d : Color → ℤ) (i : Color) := f (p i) (d i)

variable {d u : Offset s b} {z v : Parent s a b}

theorem margins (d : Offset s b) (i : Color) :
    d.1.val ≤ shift d i ∧ shift d i ≤ d.1.val+(b:ℤ) := by
  have := axis_le d.2 i
  unfold shift
  omega

theorem shifts (d : Offset s b) (i j : Color) :
    -(b:ℤ) ≤ shift d i-shift d j ∧ shift d i-shift d j ≤ b := by
  have p := margins d i
  have q := margins d j
  omega

theorem split_gap (d : Offset s b) (z : Parent s a b) (i : Color) :
    a ≤ gap s (side first z.p (shift d)) i ∧ a ≤ gap s (side second z.p (shift d)) i := by
  have v := z.space i
  have e := shifts d i (down i)
  have m : ((2*s:ℕ):ℤ)*bit i 0 = 2*((s:ℤ)*bit i 0) := by
    push_cast
    ring
  unfold gap at v
  rw [m] at v
  dsimp only [gap,side,first,second]
  omega

def cutL (d : Offset s b) (z : Parent s a b) : Arc s a :=
  liftArc (side first z.p (shift d)) (by have := z.lo; have := z.hi; omega)
    (fun i => (split_gap d z i).1)

def cutR (d : Offset s b) (z : Parent s a b) : Arc s a :=
  liftArc (side second z.p (shift d)) (by have := z.lo; have := z.hi; omega)
    (fun i => (split_gap d z i).2)

def children (p : Offset s b × Parent s a b) := (cutL p.1 p.2,cutR p.1 p.2)

theorem cutL_spec (d : Offset s b) (z : Parent s a b) :
    ∃ k : ℤ, (s:ℤ) ∣ k ∧ ∀ i, (cutL d z).p i = first (z.p i) (shift d i)+k := by
  unfold cutL
  exact lifted ..

theorem cutR_spec (d : Offset s b) (z : Parent s a b) :
    ∃ k : ℤ, (s:ℤ) ∣ k ∧ ∀ i, (cutR d z).p i = second (z.p i) (shift d i)+k := by
  unfold cutR
  exact lifted ..

def PairStep (x : Arc s a × Arc s a) (c : Color) (y : Arc s a × Arc s a) :=
  (x.1.forward c y.1 ∧ x.2=y.2) ∨ (x.1=y.1 ∧ x.2.forward c y.2)

theorem side_step {x y : Arc s a} {k : ℤ} (h : (s:ℤ) ∣ k) {w : ℤ}
    (d : ∀ i, y.p i = x.p i-w*bit i c+k) (e : w=1) :
    x.forward c y := by
  subst w
  exact ⟨k,h,by simpa only [one_mul] using d⟩

theorem side_stay {x y : Arc s a} {k : ℤ} (h : (s:ℤ) ∣ k) {w : ℤ}
    (d : ∀ i, y.p i = x.p i-w*bit i c+k) (e : w=0) :
    x=y := by
  subst w
  exact (Arc.translate h (by simpa only [zero_mul,sub_zero] using d)).symm

theorem halve {k : ℤ} (d : ((2*s:ℕ):ℤ) ∣ k) : ∃ t : ℤ, (s:ℤ) ∣ t ∧ k=2*t := by
  obtain ⟨q,rfl⟩ := d
  refine ⟨_,dvd_mul_right (s:ℤ) q,?_⟩
  push_cast
  ring

theorem interleave (d : Offset s b) (p : z.forward c v) :
    PairStep (children (d,z)) c (children (d,v)) := by
  obtain ⟨k,h,m⟩ := p
  obtain ⟨r,o,rfl⟩ := halve h
  obtain ⟨j,l,w⟩ := cutL_spec d z
  obtain ⟨n,t,q⟩ := cutR_spec d z
  obtain ⟨i,u,x⟩ := cutL_spec d v
  obtain ⟨g,f,y⟩ := cutR_spec d v
  have a₀ : (s:ℤ) ∣ i-j+r := Int.dvd_add (Int.dvd_sub u l) o
  have b₀ : (s:ℤ) ∣ g-n+r := Int.dvd_add (Int.dvd_sub f t) o
  have left : ∀ a, (cutL d v).p a =
      (cutL d z).p a - (z.p c%2)*bit a c+(i-j+r) := by
    intro a
    rw [x,w,m]
    unfold first
    by_cases e : a=c
    · subst a
      rw [bit_self,mul_one]
      omega
    rw [show bit a c=0 from ite_eq_right e,mul_zero]
    omega
  have right : ∀ a, (cutR d v).p a =
      (cutR d z).p a - (1-z.p c%2)*bit a c+(g-n+r) := by
    intro a
    rw [y,q,m]
    unfold second
    by_cases e : a=c
    · subst a
      rw [bit_self,mul_one]
      omega
    rw [show bit a c=0 from ite_eq_right e,mul_zero]
    omega
  by_cases e : z.p c%2=1
  · exact .inl ⟨side_step a₀ left e,side_stay b₀ right (by omega)⟩
  exact .inr ⟨side_stay a₀ left (by omega), side_step b₀ right (by omega)⟩

end
end Triad.Interlace
