import Sharp.Radius

open Finset

namespace TwoErasures

namespace Census
open Deletion

variable {M n m h k : ℕ}

def degree (m : ℕ) := 2*m^2+m

def slots (m h : ℕ) := 2*h^(m^2)

def batches (m h : ℕ) := h^(4*m+16)

def saving (m h : ℕ) := h^(m^2-5*m)

structure Range (m h n : ℕ) : Prop where
  dim : 16 ≤ m
  base : 4096 ≤ h
  cover : 2*(2*(m^2+9))^(m^2+9) ≤ h
  order : 2*(m^2+9)+2 ≤ h
  ink : budget m m 1 ≤ h
  low : h^degree m ≤ n
  high : n ≤ 2*h^degree m
  power : n^2 ≤ 2^h

theorem Range.pos (a : Range m h n) : 0 < h := by have := a.base; omega

theorem Range.large (a : Range m h n) : h^4 ≤ slots m h := by
  have := a.dim
  exact (Nat.pow_le_pow_right a.pos (by nlinarith : 4 ≤ m^2)).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem Range.kbound (a : Range m h n) : h ≤ slots m h :=
  (Nat.le_self_pow (by decide : 4≠0) h).trans a.large

theorem Range.rare (a : Range m h n) (half : n ≤ 2*M) :
    8*(slots m h)^2*(20*(h+1)) ≤ M := by
  have := a.dim
  have := a.base
  have g : 2*(8*2^2*(20*(h+1))) ≤ h^m := by
    apply le_trans _ (Nat.pow_le_pow_right a.pos (by omega : 2 ≤ m))
    nlinarith
  have lo : (h^(m^2))^2*h^m ≤ 2*M := by
    rw [←pow_mul,←pow_add,mul_comm (m^2)]
    exact a.low.trans half
  unfold slots
  linarith only [lo,Nat.mul_le_mul_left ((h^(m^2))^2) g]

theorem Range.margins (a : Range m h n) (half : n ≤ 2*M) :
    ∃ R, Margin M (slots m h) R h h := by
  apply radius_exists (d:=m^2+9) (by have := a.base; omega)
    a.large (a.rare half) (by omega) (a.order.trans a.kbound)
  have p := Nat.mul_le_mul_left (h^(m^2)*h^8) a.cover
  rw [show h^(m^2+9)=h^(m^2)*h^8*h by rw [pow_add,pow_succ h 8]; ring]
  unfold slots
  linarith only [p]

theorem Range.cap (a : Range m h n) (top : M ≤ n) {R : ℕ}
    (cut : slots m h*R ≤ M*h) : 2*R < h^((m+2)*m) := by
  have := a.dim
  have pos := a.pos
  have large := a.base
  have u : R ≤ h^(m^2+m+1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < slots m h by unfold slots; positivity)
    apply cut.trans
    apply (Nat.mul_le_mul_right h (top.trans a.high)).trans
    unfold slots degree
    rw [mul_assoc,←pow_succ,mul_assoc,←pow_add]
    rw [show 2*m^2+m+1=m^2+(m^2+m+1) by ring]
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 u)
  rw [mul_comm]
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (show 2 < h by omega) (by positivity))
  rw [←pow_succ]
  exact Nat.pow_le_pow_right pos (by nlinarith)
#print axioms TwoErasures.Census.Range.cap

theorem Range.fits (a : Range m h n) {C : ℕ}
    (b : C ≤ budget m m 1 * h^((m+2)*(m+2))) :
    16*(4*h^8)*(h+1)*C ≤ batches m h*slots m h := by
  have := a.base
  have u := b.trans (Nat.mul_le_mul_right _ a.ink)
  have k := Nat.mul_le_mul_left (16*(4*h^8)) (show h+1 ≤ 2*h by omega)
  apply (Nat.mul_le_mul k u).trans
  have e : batches m h * slots m h=2*h^2*(h^8*h*h*h^((m+2)*(m+2))) := by
    unfold batches slots
    rw [mul_left_comm _ 2,mul_assoc 2,←pow_add,←pow_succ,←pow_succ,←pow_add,←pow_add]
    rw [show 4*m+16+m^2=2+(8+1+1+(m+2)*(m+2)) by ring]
  rw [e]
  linarith only [Nat.mul_le_mul_right (h^8*h*h*h^((m+2)*(m+2)))
    (show 128 ≤ 2*h^2 by nlinarith)]

theorem Range.supply (a : Range m h n) (half : n ≤ 2*M) (top : M ≤ n)
    (div : slots m h+1 ∣ M) : Supply M (slots m h) (batches m h) := by
  obtain ⟨R,g⟩ := a.margins half
  have bound : M ≤ 2^h := top.trans ((Nat.le_self_pow (by decide : 2≠0) n).trans a.power)
  have cap := a.cap top g.small
  have size : h^(m^2) ≤ h^(m*m) := by rw [sq m]
  obtain ⟨C,F,paint,colors,det⟩ := coloring a.pos size cap
  exact (g.abundant bound).choose (by change 0 < slots m h; have := g.cuts; omega)
    div bound paint det (a.fits colors)
#print axioms TwoErasures.Census.Range.supply

theorem Range.width (a : Range m h n) :
    saving m h*((slots m h+1)*(batches m h*h+1)+3) ≤ n := by
  have base := a.base
  have p := a.pos
  have big := a.dim
  have g : slots m h+1 ≤ 3*h^(m^2) := by
    unfold slots
    have := Nat.one_le_pow (m^2) h p
    omega
  have f : batches m h*h+1 ≤ 2*h^(4*m+16+1) := by
    unfold batches
    rw [←pow_succ]
    have := Nat.one_le_pow (4*m+16+1) h p
    omega
  have q : (slots m h+1)*(batches m h*h+1)+3 ≤ 9*h^(m^2+(4*m+16+1)) := by
    have y := Nat.one_le_pow (m^2+(4*m+16+1)) h p
    rw [pow_add h (m^2)] at y ⊢
    linarith only [Nat.mul_le_mul g f,y]
  apply (Nat.mul_le_mul_left _ q).trans
  apply le_trans _ a.low
  unfold saving degree
  rw [mul_left_comm,←pow_add,mul_comm 9]
  apply (Nat.mul_le_mul_left _ (show 9 ≤ h by omega)).trans
  rw [←pow_succ]
  have : 5*m ≤ m^2 := by nlinarith
  exact Nat.pow_le_pow_right p (by omega)

theorem Range.upper (a : Range m h n) : Upper n (24/saving m h) := by
  have u := a.kbound
  have := a.base
  have k4 : 4 ≤ slots m h := by omega
  have l := a.rare (M:=n) (by omega)
  have size : 2*(slots m h+1)^2 ≤ n := by nlinarith [Nat.zero_le ((slots m h)^2*h)]
  have p := a.pos
  have big := a.dim
  have d : 2 ≤ saving m h := by
    have e : 5*m < m^2 := by nlinarith
    exact (by omega : 2 ≤ h).trans (Nat.le_self_pow (by omega : m^2-5*m ≠ 0) h)
  have bound : saving m h ≤ slots m h :=
    (Nat.pow_le_pow_right p (Nat.sub_le (m^2) (5*m))).trans (Nat.le_mul_of_pos_left _ (by decide))
  exact assemble_upper k4 size (by unfold batches; positivity) d bound a.width a.power
    (fun _ x y z => a.supply x y z)
#print axioms TwoErasures.Census.Range.upper
end Census
end TwoErasures
