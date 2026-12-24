import Interlace.Split

/-! A parity check on the three offsets ensures that a legal step within admitted pairs projects to a step on the parent. -/
namespace Triad.Interlace
noncomputable section
open scoped Classical
variable {s a b : ℕ} {c : Color} {d u : Offset s b} {z v : Parent s a b}
  {x y : Arc s a} {r t : ℤ}

def parity (d : Offset s b) : Fin 2 :=
  ⟨((shift d 0+shift d 1+shift d 2)%2).toNat,by omega⟩

def sameShift (d u : Offset s b) (r t : ℤ) (i : Color) :=
  2*shift u i = 2*shift d i+r-t

def scaled (x : Arc s a) (w : Color → ℤ) (y : Arc s a) :=
  ∃ k : ℤ, (s:ℤ) ∣ k ∧ ∀ i, y.p i = x.p i-w i+k

def Align (F : ℤ → ℤ → ℤ) (d : Offset s b) (z : Parent s a b)
    (u : Offset s b) (v : Parent s a b) (w : Color → ℤ) (r : ℤ) :=
  ∀ i, F (v.p i) (shift u i) = F (z.p i) (shift d i) - w i + r

variable {w m : Color → ℤ}

theorem fixed (e : x=y) : scaled x 0 y := by
  subst y
  exact ⟨0,dvd_zero _,by simp⟩

theorem alignL (p : scaled (cutL d z) w (cutL u v)) :
    ∃ r : ℤ, (s:ℤ) ∣ r ∧ Align first d z u v w r := by
  obtain ⟨i,h,l⟩ := cutL_spec d z
  obtain ⟨j,g,n⟩ := cutL_spec u v
  obtain ⟨k,t,q⟩ := p
  refine ⟨i+k-j,Int.dvd_sub (Int.dvd_add h t) g,?_⟩
  intro c
  specialize q c
  rw [n,l] at q
  omega

theorem alignR (p : scaled (cutR d z) w (cutR u v)) :
    ∃ r : ℤ, (s:ℤ) ∣ r ∧ Align second d z u v w r := by
  obtain ⟨i,h,l⟩ := cutR_spec d z
  obtain ⟨j,g,n⟩ := cutR_spec u v
  obtain ⟨k,t,q⟩ := p
  refine ⟨i+k-j,Int.dvd_sub (Int.dvd_add h t) g,?_⟩
  intro c
  specialize q c
  rw [n,l] at q
  omega

theorem apart (p : Align first d z u v w r) (q : Align second d z u v m t)
    (four : (4:ℤ) ∣ r-t) (i : Color) (e : w i=0) (f : m i=0) : sameShift d u r t i := by
  specialize p i
  specialize q i
  unfold first at p
  unfold second at q
  unfold sameShift
  omega

theorem combined (p : Align first d z u v w r) (q : Align second d z u v m t)
    (i : Color) : v.p i = z.p i - (w i + m i) + (r+t) := by
  specialize p i
  specialize q i
  unfold first at p
  unfold second at q
  omega

theorem offsets (h : (s:ℤ) ∣ r-t) (w : ∀ i, sameShift d u r t i) :
    d=u ∧ r=t := by
  obtain ⟨i,hi⟩ := has_origin d
  obtain ⟨j,hj⟩ := has_origin u
  have p := w i
  have q := w j
  unfold sameShift at p q
  have vi := margins u i
  have vj := margins d j
  have x := d.1.isLt
  have y := u.1.isLt
  have m := bounded_zero h (by omega) (by omega)
  have e : d.1=u.1 := Fin.ext (by omega)
  refine ⟨Prod.ext e (sector_inj ?_),by omega⟩
  have all : ∀ i, axis u.2 i = axis d.2 i := by
    intro k
    specialize w k
    unfold sameShift shift at w
    omega
  have a0 := all 0
  have a1 := all 1
  have a2 := all 2
  simp only [axis,ite_true,show (1:Color)≠0 by decide,show (2:Color)≠0 by decide,
    show (2:Color)≠1 by decide,ite_false] at a0 a1 a2
  exact Prod.ext a0.symm (Prod.ext a1.symm a2.symm)

theorem twice (d : (s:ℤ) ∣ t) : ((2*s:ℕ):ℤ) ∣ t+t := by
  obtain ⟨j,rfl⟩ := d
  refine ⟨j,?_⟩
  push_cast
  ring

theorem children_inj (even : (4:ℤ) ∣ s) :
    Function.Injective (children (s:=s) (a:=a) (b:=b)) := by
  rintro ⟨d,z⟩ ⟨u,v⟩ eq
  have A : cutL d z = cutL u v := congrArg Prod.fst eq
  have B : cutR d z = cutR u v := congrArg Prod.snd eq
  obtain ⟨r,h,p⟩ := alignL (fixed A)
  obtain ⟨t,j,q⟩ := alignR (fixed B)
  have f := Int.dvd_sub h j
  obtain ⟨e,rfl⟩ := offsets f (fun i => apart p q (dvd_trans even f) i rfl rfl)
  refine Prod.ext e (Arc.translate (twice h) ?_).symm
  intro i
  simpa only [Pi.zero_apply,zero_add,sub_zero] using combined p q i

def uses (c : Color) (w m : Color → ℤ) :=
  ∀ i, 0 ≤ w i ∧ 0 ≤ m i ∧ w i + m i = bit i c

theorem near (p : Align first d z u v w r) (q : Align second d z u v m t)
    (action : uses c w m) (i : Color) :
    -2 ≤ 2*shift u i - 2*shift d i - (r-t) ∧ 2*shift u i - 2*shift d i - (r-t) ≤ 2 := by
  specialize p i
  specialize q i
  have h := action i
  have a : bit i c ≤ 1 := by unfold bit; split <;> decide
  unfold first at p
  unfold second at q
  omega

theorem parity_forces (four : (4:ℤ) ∣ r-t) (p : Align first d z u v w r)
    (q : Align second d z u v m t) (action : uses c w m) (e : parity d=parity u) :
    ∀ i, sameShift d u r t i := by
  have off (i : Color) (ne : i≠c) : sameShift d u r t i := by
    have h := action i
    rw [show bit i c=0 from ite_eq_right ne] at h
    exact apart p q four i (by omega) (by omega)
  have p := near p q action c
  have k := congrArg Fin.val e
  dsimp only [parity] at k
  intro i
  by_cases a : i=c
  · subst i
    have all : ∀ c : Color, c=0 ∨ c=1 ∨ c=2 := by decide
    unfold sameShift at off ⊢
    rcases all c with h|h|h
    · subst c
      have j := off 1 (by decide)
      have m := off 2 (by decide)
      omega
    · subst c
      have j := off 0 (by decide)
      have m := off 2 (by decide)
      omega
    subst c
    have j := off 0 (by decide)
    have m := off 1 (by decide)
    omega
  exact off _ a

theorem read (even : (4:ℤ) ∣ s) (p : scaled (cutL d z) w (cutL u v))
    (q : scaled (cutR d z) m (cutR u v)) (action : uses c w m) (e : parity d=parity u) :
    d=u ∧ z.forward c v := by
  obtain ⟨r,h,p⟩ := alignL p
  obtain ⟨t,j,q⟩ := alignR q
  have f := Int.dvd_sub h j
  obtain ⟨l,rfl⟩ := offsets f (parity_forces (dvd_trans even f) p q action e)
  refine ⟨l,r+r,twice h,?_⟩
  intro i
  rw [combined p q,(action i).2.2]

theorem decode (even : (4:ℤ) ∣ s)
    (p : PairStep (children (d,z)) c (children (u,v))) (e : parity d=parity u) :
    d=u ∧ z.forward c v := by
  have pos (i : Color) : 0 ≤ bit i c := by unfold bit;split <;> decide
  rcases p with ⟨l,f⟩|⟨f,l⟩
  · exact read (w:=fun i => bit i c) even l (fixed f)
      (fun i => ⟨pos i,le_rfl,add_zero _⟩) e
  exact read (m:=fun i => bit i c) even (fixed f) l
    (fun i => ⟨le_rfl,pos i,zero_add _⟩) e

end
end Triad.Interlace
