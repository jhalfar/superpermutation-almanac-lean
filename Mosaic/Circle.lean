import Mosaic.One

/- The three monochromatic intervals give an embedding even with unit gaps. -/
namespace Triad.Interlace.Mosaic.Circle
noncomputable section
open scoped Classical
variable {s : ℕ} {x y : Arc s 1} {c : Color}

theorem room (x : Arc s 1) : 3 ≤ s := by
  have b := x.gaps
  omega

def offset (x : Arc s 1) (i : ℤ) := (i-x.p 0) % s

def tone (x : Arc s 1) (u : ℤ) : Color :=
  if u < x.p 1 - x.p 0 then 1 else if u < x.p 2 - x.p 0 then 2 else 0

def last (x : Arc s 1) (c : Color) := x.p c - x.p 0 - 1 + s * bit c 0

def pigment (x : Arc s 1) (i : ℤ) := tone x (offset x i)

def letter (x : Arc s 1) (j : Fin s) := pigment x j.val

theorem ins (x : Arc s 1) (i : ℤ) : 0 ≤ offset x i ∧ offset x i < s := by
  have r := room x
  exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩

theorem classes (c : Color) : c=0 ∨ c=1 ∨ c=2 := by decide +revert

theorem inlast (x : Arc s 1) (c : Color) : 0 ≤ last x c ∧ last x c < s := by
  have b := x.gaps
  rcases classes c with rfl|rfl|rfl <;>
    simp only [last, bit_self, show bit 1 0=0 by decide, show bit 2 0=0 by decide, mul_one, mul_zero] <;> omega

theorem offset_mod (x : Arc s 1) (i : ℤ) :
    offset x (i % s) = offset x i := by
  unfold offset
  rw [Int.sub_emod (i % (s:ℤ)),Int.emod_emod,← Int.sub_emod]

theorem shift (x : Arc s 1) (i j : ℤ) : offset x (i+j)=(offset x i+j)%s := by
  unfold offset
  rw [show i+j-x.p 0=i-x.p 0+j by omega,Int.add_emod ((i-x.p 0) % (s:ℤ)),Int.emod_emod,← Int.add_emod]

theorem last_mem (x : Arc s 1) (c : Color) : ∃ j : Fin s, offset x j.val = last x c := by
  let i := x.p 0 + last x c
  have b := inlast x c
  have q := room x
  have z : 0 ≤ i % s := Int.emod_nonneg _ (by omega)
  have f : i % s < s := Int.emod_lt_of_pos _ (by omega)
  refine ⟨⟨(i % s).toNat,by omega⟩,?_⟩
  rw [Int.toNat_of_nonneg z,offset_mod,offset]
  rw [show i-x.p 0=last x c by unfold i;omega]
  exact Int.emod_eq_of_lt b.1 b.2

theorem offset_injective (x : Arc s 1) :
    Function.Injective (fun i : Fin s => offset x i.val) := by
  intro i j e
  have d := congrArg (fun z : ℤ => (z + x.p 0) % s) e
  dsimp only [offset] at d
  rw [Int.add_emod _ (x.p 0),Int.emod_emod,← Int.add_emod,sub_add_cancel] at d
  symm at d
  rw [Int.add_emod _ (x.p 0),Int.emod_emod,← Int.add_emod,sub_add_cancel] at d
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at d
  exact Fin.ext (by omega)

theorem one_more (x : Arc s 1) (i : ℤ) :
    offset x (i+1) = if offset x i+1=s then 0 else offset x i+1 := by
  have d := ins x i
  rw [shift]
  split
  · rename_i h
    rw [h,Int.emod_self]
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem site (x : Arc s 1) (c : Color) (i : ℤ) :
    (pigment x i=c ∧ pigment x (i+1)=up c) ↔ offset x i=last x c := by
  have b := x.gaps
  have e := ins x i
  have q01 : up 0=1 := by decide
  have q12 : up 1=2 := by decide
  have q20 : up 2=0 := by decide
  rcases classes c with rfl|rfl|rfl <;>
    simp only [pigment,tone,last,one_more,bit_self, show bit 1 0=0 by decide,
      show bit 2 0=0 by decide,mul_one,mul_zero,q01,q12,q20] <;> split_ifs <;> (try simp +decide) <;> omega

theorem spectral (x : Arc s 1) (i : ℤ) :
    pigment x (i+1) = pigment x i ∨ pigment x (i+1) = up (pigment x i) := by
  have b := x.gaps
  have e := ins x i
  simp only [pigment,tone,one_more]
  split_ifs <;> (try decide) <;> omega

theorem serial (x : Arc s 1) (c : Color) (i : ℤ) :
    offset x i=last x c ↔ (s:ℤ) ∣ i+1-x.p c := by
  have v := inlast x c
  rw [offset,← Int.emod_eq_of_lt v.1 v.2,Int.emod_eq_emod_iff_emod_sub_eq_zero,
    ← Int.dvd_iff_emod_eq_zero]
  have z : i-x.p 0-last x c = i+1-x.p c-s*bit c 0 := by unfold last;omega
  rw [z]
  have d : (s:ℤ) ∣ s*bit c 0 := dvd_mul_right _ _
  exact ⟨fun h => by simpa only [sub_add_cancel] using Int.dvd_add h d,fun h => Int.dvd_sub h d⟩

def index (x : Arc s 1) (i : ℤ) : Fin s :=
  ⟨(i % s).toNat,by
    have d := room x
    have q : 0 ≤ i % s := Int.emod_nonneg _ (by omega)
    have z : i % s < s := Int.emod_lt_of_pos _ (by omega)
    omega⟩

theorem at_index (x y : Arc s 1) (i : ℤ) : letter x (index y i)=pigment x i := by
  have b := room x
  have q : 0 ≤ i % s := Int.emod_nonneg _ (by omega)
  simp only [letter,index,Int.toNat_of_nonneg q,pigment,offset_mod]

theorem inj : Function.Injective (letter (s:=s)) := by
  intro x y e
  have u (i : ℤ) : pigment x i=pigment y i := by
    rw [← at_index x x,← at_index y x,e]
  have d (c : Color) : (s:ℤ) ∣ x.p c-y.p c := by
    have q : (s:ℤ) ∣ x.p c-1+1-x.p c := by simp
    rw [← serial,← site,u,u,site,serial,sub_add_cancel] at q
    exact q
  have h := x.gaps
  have k := y.gaps
  have a : x.p 0=y.p 0 := sub_eq_zero.mp
    (bounded_zero (d 0) (by have := x.lo; have := y.hi;omega) (by have := y.lo;have := x.hi;omega))
  exact Arc.same a (sub_eq_zero.mp (bounded_zero (d 1) (by omega) (by omega)))
    (sub_eq_zero.mp (bounded_zero (d 2) (by omega) (by omega)))

theorem move (p : Arc.forward x c y) (i : ℤ) :
    pigment y i = if offset x i=last x c then up c else pigment x i := by
  obtain ⟨k,d,b⟩ := p
  have v : offset y i = offset x (i+bit 0 c) := by
    unfold offset
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.dvd_iff_emod_eq_zero,b]
    rw [show i - (x.p 0 - bit 0 c + k) - (i + bit 0 c - x.p 0) = -k by omega]
    obtain ⟨t,rfl⟩ := d
    exact ⟨-t,(mul_neg _ _).symm⟩
  have e := ins x i
  have j := x.gaps
  have n := y.gaps
  rw [b 0,b 1,b 2] at n
  rcases classes c with rfl|rfl|rfl <;>
    simp only [pigment,tone,last,v,b,bit_self, show bit 1 0=0 by decide,
      show bit 2 0=0 by decide,show bit 0 1=0 by decide,show bit 0 2=0 by decide,
      show bit 1 2=0 by decide,show bit 2 1=0 by decide,
      add_zero,one_more,mul_one,mul_zero,show up 0=1 by decide,show up 1=2 by decide,
      show up 2=0 by decide] <;> split_ifs <;> first | rfl | omega

theorem writes (p : Arc.forward x c y) : Turn (letter x) c (letter y) := by
  obtain ⟨i,m⟩ := last_mem x c
  refine ⟨i,((site x c i.val).mpr m).1,?_,?_⟩
  · rw [letter,move p,ite_eq_left m]
  intro j n
  have d : offset x j.val ≠ last x c := fun z => n (offset_injective x (z.trans m.symm))
  rw [letter,letter,move p,ite_eq_right d]

theorem next_ne (x : Arc s 1) (j : Fin s) : index x (j.val+1 : ℤ) ≠ j := by
  intro e
  have b := room x
  have t := congrArg Fin.val e
  dsimp only [index] at t
  by_cases h : (j.val:ℤ)+1=s
  · rw [h,Int.emod_self] at t
    omega
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at t
  omega

theorem single (x : Arc s 1) (c : Color) (i : ℤ) (h : pigment x i=c)
    (b : ¬ x.live c) : offset x i=last x c := by
  have w := x.gaps
  have t := ins x i
  unfold Arc.live at b
  rcases classes c with rfl|rfl|rfl <;>
    simp only [pigment,tone,last,gap_zero,gap_one,gap_two,bit_self, show bit 1 0=0 by decide,
      show bit 2 0=0 by decide,mul_one,mul_zero] at h b ⊢ <;>
      split_ifs at h <;> (try simp +decide at h) <;> omega

theorem reads (h : Turn (letter x) c (letter y)) : Arc.forward x c y := by
  obtain ⟨i,p,q,d⟩ := h
  have b : offset x i.val=last x c := by
    have link := d _ (next_ne x i)
    rw [at_index,at_index] at link
    apply (site _ _ _).mp
    refine ⟨p,?_⟩
    have h := spectral y i.val
    have k := spectral x i.val
    change pigment x i.val=c at p
    change pigment y i.val=up c at q
    rw [p] at k
    rw [q,← link] at h
    rcases k with l|l
    · rw [l] at h
      exact False.elim ((show ∀ a : Color, ¬(a=up a ∨ a=up (up a)) by decide) c h)
    exact l
  have z : x.live c := by
    by_contra nf
    obtain ⟨j,l⟩ := last_mem y c
    have k := ((site y c j.val).mpr l).1
    change letter y j=c at k
    have e : j≠i := by rintro rfl;exact ne_up c (k.symm.trans q)
    exact e (offset_injective x ((single x c j.val ((d j e).trans k) nf).trans b.symm))
  obtain ⟨u,v⟩ := z.forward
  have a : u=y := by
    apply inj
    funext j
    by_cases e : j=i
    · subst j
      rw [letter,move v,ite_eq_left b]
      exact q.symm
    have f : offset x j.val≠last x c := fun g => e (offset_injective x (g.trans b.symm))
    rw [letter,move v,ite_eq_right f]
    exact d j e
  exact a ▸ v

def fixed (s : ℕ) : Faithful s 1 (Fin s) where
  word := ⟨letter,inj⟩
  step := ⟨reads,writes⟩

end
end Triad.Interlace.Mosaic.Circle
