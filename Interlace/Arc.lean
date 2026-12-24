import Triad.Heights
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Three boundary positions, lifted so that the first is in a
fixed fundamental interval. A lower bound on each gap leaves
an arbitrary nonnegative amount of spare space. -/
namespace Triad.Interlace
noncomputable section
open scoped Classical
variable {s a L : ℕ} {c : Color}

def gap (s : ℕ) (p : Color → ℤ) (c : Color) :=
  p c - p (down c) + s*bit c 0

@[ext] structure Arc (s a : ℕ) where
  p : Color → ℤ
  lo : 0 ≤ p 0
  hi : p 0 < s
  space : ∀ i, a ≤ gap s p i

theorem gap_zero (p : Color → ℤ) : gap s p 0 = p 0 - p 2 + s := by
  simp only [gap, show down 0=2 by decide,bit_self,mul_one]

theorem gap_one (p : Color → ℤ) : gap s p 1 = p 1 - p 0 := by
  simp only [gap, show down 1=0 by decide,show bit 1 0=0 by decide,mul_zero,add_zero]

theorem gap_two (p : Color → ℤ) : gap s p 2 = p 2 - p 1 := by
  simp only [gap, show down 2=1 by decide,show bit 2 0=0 by decide,mul_zero,add_zero]

theorem gap_add (p : Color → ℤ) (k : ℤ) (i : Color) :
    gap s (fun j => p j + k) i = gap s p i := by
  dsimp only [gap]
  omega

theorem bounded_zero {u : ℤ} (d : (s:ℤ) ∣ u) (l : -(s:ℤ) < u) (r : u < s) : u=0 :=
  Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by omega)

theorem multiple (v : ℤ) (s : ℕ) : (s:ℤ) ∣ v%s-v := by
  rw [Int.dvd_iff_emod_eq_zero,← Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.emod_emod]

def liftArc (p : Color → ℤ) (pos : 0<s) (room : ∀ i, a ≤ gap s p i) : Arc s a := by
  let k := p 0%s-p 0
  have eq : p 0 + k = p 0%s := by unfold k; omega
  refine ⟨fun i => p i+k,?_,?_,?_⟩
  · rw [eq]
    exact Int.emod_nonneg _ (by omega)
  · rw [eq]
    exact Int.emod_lt_of_pos _ (by omega)
  intro i
  rw [gap_add]
  exact room i

theorem lifted (p : Color → ℤ) (pos : 0<s) (room : ∀ i, a ≤ gap s p i) :
    ∃ k : ℤ, (s:ℤ) ∣ k ∧ ∀ i, (liftArc p pos room).p i = p i+k :=
  ⟨_,multiple (p 0) s,fun _ => rfl⟩

namespace Arc
variable {x y z : Arc s a}

def forward (x : Arc s a) (c : Color) (y : Arc s a) : Prop :=
  ∃ k : ℤ, (s:ℤ) ∣ k ∧ ∀ i, y.p i = x.p i-bit i c+k

def live (x : Arc s a) (c : Color) : Prop := a < gap s x.p c

theorem translate {u : ℤ} (d : (s:ℤ) ∣ u) (e : ∀ i, x.p i = y.p i+u) : x=y := by
  have b := e 0
  have k := x.lo
  have l := x.hi
  have m := y.lo
  have n := y.hi
  have t := bounded_zero d (by omega) (by omega)
  ext i
  simpa only [t,add_zero] using e i

theorem forward.unique (p : forward x c y) (q : forward x c z) : y=z := by
  obtain ⟨k,d,b⟩ := p
  obtain ⟨j,e,r⟩ := q
  apply translate (Int.dvd_sub d e)
  intro i
  rw [b,r]
  omega

theorem forward.once (p : forward x c z) (q : forward y c z) : x=y := by
  obtain ⟨k,d,b⟩ := p
  obtain ⟨j,e,r⟩ := q
  apply translate (Int.dvd_sub e d)
  intro i
  have u := b i
  have v := r i
  omega

theorem forward.present (p : forward x c y) : live x c ∧ live y (up c) := by
  obtain ⟨k,d,b⟩ := p
  have f := y.space c
  have t := x.space (up c)
  have a : bit (down c) c=0 := by simpa only [up_down] using bit_up (down c)
  unfold live
  simp only [gap,b,bit_self,down_up,up_bit,a] at f t ⊢
  omega

theorem live.forward (p : live x c) : ∃ y, Arc.forward x c y := by
  let v (i : Color) := x.p i-bit i c
  have r : ∀ i, a ≤ gap s v i := by
    intro i
    have e := x.space i
    have h : 0 ≤ bit (down i) c := by unfold bit;split <;> decide
    unfold live at p
    dsimp only [v,gap] at p e ⊢
    by_cases q : i=c
    · subst i
      rw [bit_self]
      omega
    rw [show bit i c=0 from ite_eq_right q]
    omega
  have u := x.lo
  have t := x.hi
  exact ⟨_,lifted v (by omega) r⟩

theorem live.reverse (p : live x c) : ∃ y, Arc.forward y (down c) x := by
  let v (i : Color) := x.p i+bit i (down c)
  have r : ∀ i, a ≤ gap s v i := by
    intro i
    have e := x.space i
    have h : 0 ≤ bit i (down c) := by unfold bit;split <;> decide
    unfold live at p
    dsimp only [v,gap] at p e ⊢
    by_cases q : i=c
    · subst i
      rw [bit_self]
      omega
    have n : down i ≠ down c := fun z => q (by simpa only [up_down] using congrArg up z)
    rw [show bit (down i) (down c)=0 from ite_eq_right n]
    omega
  have u := x.lo
  have t := x.hi
  have pos : 0<s := by omega
  obtain ⟨k,d,b⟩ := lifted v pos r
  refine ⟨liftArc v pos r, -k,Int.dvd_neg.mpr d,?_⟩
  intro i
  rw [b]
  dsimp only [v]
  omega

theorem gaps (x : Arc s a) :
    a ≤ x.p 0 - x.p 2 + s ∧ a ≤ x.p 1 - x.p 0 ∧ a ≤ x.p 2 - x.p 1 := by
  simpa only [gap_zero,gap_one,gap_two] using And.intro (x.space 0) (And.intro (x.space 1) (x.space 2))

def box (x : Arc s a) : Fin s × Fin (s-3*a+1) × Fin (s-3*a+1) := by
  have h := x.gaps
  have l := x.lo
  have t := x.hi
  exact (⟨(x.p 0).toNat,by omega⟩,⟨(x.p 1-x.p 0-a).toNat,by omega⟩,
    ⟨(x.p 2-x.p 1-a).toNat,by omega⟩)

theorem same {x y : Arc s a} (u : x.p 0=y.p 0) (v : x.p 1=y.p 1) (w : x.p 2=y.p 2) :
    x=y := by
  ext i
  fin_cases i
  · exact u
  · exact v
  exact w

theorem box_inj : Function.Injective (box (s:=s) (a:=a)) := by
  intro x y e
  have h := x.gaps
  have k := y.gaps
  have u := x.lo
  have v := y.lo
  have r := congrArg (fun b => b.1.val) e
  have m := congrArg (fun b => b.2.1.val) e
  have n := congrArg (fun b => b.2.2.val) e
  dsimp only [box] at r m n
  exact same (by omega) (by omega) (by omega)

instance (s a : ℕ) : Fintype (Arc s a) := Fintype.ofInjective box box_inj

theorem stock (e : 3*a+L=s) : Fintype.card (Arc s a) ≤ s*(L+1)^2 := by
  have q := Fintype.card_le_of_injective (box (s:=s) (a:=a)) box_inj
  simpa only [Fintype.card_prod,Fintype.card_fin,show s-3*a=L by omega,sq] using q

theorem gap_ok (p : Color → ℤ) (x : a ≤ p 0-p 2+s) (y : a ≤ p 1-p 0)
    (z : a ≤ p 2-p 1) : ∀ i, a ≤ gap s p i := by
  intro i
  fin_cases i
  · exact (show a ≤ gap s p 0 by rw [gap_zero]; exact x)
  · exact (show a ≤ gap s p 1 by rw [gap_one];exact y)
  exact (show a ≤ gap s p 2 by rw [gap_two];exact z)

abbrev Room (s L : ℕ) := Fin s × Fin (L/2+1) × Fin (L/2+1)

def small (r : Room s L) (a : ℕ) (i : Color) : ℤ :=
  if i=0 then r.1.val
  else if i=1 then r.1.val+(a:ℤ)+r.2.1.val
  else r.1.val+(a:ℤ)+r.2.1.val+a+r.2.2.val

def build (e : 3*a+L=s) (r : Room s L) : Arc s a := by
  refine ⟨small r a, by simp [small],by simp [small],?_⟩
  apply gap_ok
  · simp only [small,ite_true,show (2:Color)≠0 by decide,show (2:Color)≠1 by decide,ite_false]
    omega
  · simp only [small,ite_true,show (1:Color)≠0 by decide,ite_false]
    omega
  simp only [small,ite_true,show (2:Color)≠0 by decide,show (2:Color)≠1 by decide,
    show (1:Color)≠0 by decide,ite_false]
  omega

theorem build_inj (e : 3*a+L=s) : Function.Injective (build e) := by
  intro u v q
  have b (c : Color) := congrArg (fun x => x.p c) q
  have j := b 0
  have k := b 1
  have m := b 2
  simp [build,small] at j k m
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

theorem enough (e : 3*a+L=s) : s*(L/2+1)^2 ≤ Fintype.card (Arc s a) := by
  have q := Fintype.card_le_of_injective (build e) (build_inj e)
  simpa only [Room,Fintype.card_prod,Fintype.card_fin,sq] using q

def thin (x : Arc s a) (c : Color) : Fin s × Fin (s-3*a+1) :=
  (x.box.1,if c=1 then x.box.2.2 else x.box.2.1)

theorem thin_inj {x y : Arc s a} (u : ¬ x.live c) (v : ¬ y.live c) (h : x.thin c=y.thin c) :
    x=y := by
  have l := x.lo
  have r := y.lo
  have j := x.gaps
  have k := y.gaps
  have i := congrArg (fun z => z.1.val) h
  have m := congrArg (fun z => z.2.val) h
  dsimp only [thin,box] at i m
  have all : ∀ c : Color, c=0 ∨ c=1 ∨ c=2 := by decide
  unfold live at u v
  rcases all c with e|e|e
  · rw [e,gap_zero] at u v
    rw [e,ite_eq_right (by decide : (0:Color)≠1),ite_eq_right (by decide : (0:Color)≠1)] at m
    dsimp only at m
    exact same (by omega) (by omega) (by omega)
  · rw [e,gap_one] at u v
    rw [e,ite_eq_left rfl,ite_eq_left rfl] at m
    dsimp only at m
    exact same (by omega) (by omega) (by omega)
  rw [e,gap_two] at u v
  rw [e,ite_eq_right (by decide : (2:Color)≠1),ite_eq_right (by decide : (2:Color)≠1)] at m
  dsimp only at m
  exact same (by omega) (by omega) (by omega)

theorem scarce (e : 3*a+L=s) (c : Color) :
    Fintype.card {x : Arc s a // ¬ x.live c} ≤ s*(L+1) := by
  have j := Fintype.card_le_of_injective (fun x : {x : Arc s a // ¬ x.live c} => thin x.val c)
    (fun x y h => Subtype.ext (thin_inj x.property y.property h))
  simpa only [Fintype.card_prod,Fintype.card_fin,show s-3*a=L by omega] using j

end Arc
end
end Triad.Interlace
