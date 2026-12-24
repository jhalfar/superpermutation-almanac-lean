import Mosaic.Supply
import Mosaic.Shading
import Mosaic.Round
import Interlace.Label
import Triad.Suffix
import Mathlib.Data.Nat.Prime.Basic

/-! Interface with the old matching rule. At one chosen tape length
use the checksum matching. Elsewhere preserve the previous rule. -/
namespace Triad.Interlace
noncomputable section
open scoped Classical
open Finset
variable {s a r m t : ℕ} {I B C D : Type}

theorem Pack.short_place {P : Pack s a I B C}
    (w : P.Short m) (f : Fin t ≃ I) (g : C ≃ D) : (P.place f g).Short m := by
  obtain ⟨use,card,cover⟩ := w
  refine ⟨fun b => (use b).image f.symm,fun b => card_image_le.trans (card _),?_⟩
  intro b x y i e
  exact mem_image.mpr ⟨f i,cover b x y (f i) e,f.symm_apply_apply _⟩

end
end Triad.Interlace

namespace Triad.Cylinder
noncomputable section
set_option exponentiation.threshold 3000
open scoped Classical
open Finset Tile
variable {m : ℕ}
variable {s t : ℕ} {a : ℕ} {B : Type} {w v : Tape t} {c : Color} {i j : Fin t}

abbrev Palette := Fin 2 → Color
abbrev Charge := Palette × Color

structure Rule (t : ℕ) where
  forward : Tape t → Color → Fin t → Prop
  reverse : Tape t → Color → Fin t → Prop
  stamp : Tape t → Charge
  lost : Color → Finset (Tape t)
  same : ∀ {w c}, (∃ i, forward w c i) ↔ ∃ i, reverse w c i
  shade : ∀ {w c i}, forward w c i → w i=c
  hue : ∀ {w c i}, reverse w c i → w i=c
  unique : ∀ {w c i j}, forward w c i → forward w c j → i=j
  once : ∀ {w c i j}, reverse w c i → reverse w c j → i=j
  opposite : ∀ {w v c i}, Switch w v c i → (forward w c i ↔ reverse v (up c) i)
  paid : ∀ {w v c i}, Switch w v c i → forward w c i → stamp w=stamp v
  time : ∀ {w v c i j}, Switch w v c i → reverse v (up c) j → j.val<i.val →
    stamp w=stamp v → ∃ k, forward w c k ∧ k.val<i.val
  skipped : ∀ {w c}, w ∈ lost c ↔ ¬ ∃ i, forward w c i

def sharp (R : Rule t) := ∀ c, (R.lost c).card*3^51 ≤ 200*3^t

def certified (P : Interlace.Pack s a (Fin t) B Palette) : Rule t := by
  refine ⟨P.go,P.back,P.badge,P.loss,P.has_go.trans P.has_back.symm,P.site_go,
    P.site_back,P.go_once,P.back_once,P.opposite,P.paid,?_,?_⟩
  · intro w v c i j e a lt d
    exact (lt.ne (congrArg Fin.val (P.restricted e a d).symm)).elim
  intro w c
  simp [Interlace.Pack.loss,P.has_go]

def usual (t : ℕ) : Rule t where
  forward := Left
  reverse := Right
  stamp _ := 0
  lost := missed t
  same := left_exists.trans right_exists.symm
  shade := Left.color
  hue := Right.color
  unique := Left.unique
  once := Right.unique
  opposite := Switch.chosen
  paid _ _ := rfl
  time e a l _ := no_block e a l
  skipped := missed_iff

theorem palette_card : Fintype.card Palette=3^2 := by
  rw [Fintype.card_pi_const,Fintype.card_fin]

theorem charge_card : Fintype.card Charge=3^3 := by
  rw [Fintype.card_prod,palette_card,Fintype.card_fin]
  exact (pow_succ 3 2).symm

theorem size_bounds : 0<Interlace.size ∧ Interlace.size≤3^266 :=
  ⟨by decide,Interlace.small⟩

def Rule.Compact (R : Rule t) (m : ℕ) :=
  ∃ use : Tape t → Finset (Fin t), (∀ w, (use w).card ≤ m) ∧
    (∀ {w v c i}, Switch w v c i → R.stamp w=R.stamp v → use w=use v) ∧
    (∀ {w c i}, R.forward w c i → i∈use w) ∧
    (∀ {w c i}, R.reverse w c i → i∈use w)

theorem compact_of_short (P : Interlace.Pack s a (Fin t) B Palette) (p : P.Short m) :
    (certified P).Compact m := by
  obtain ⟨use,card,cover⟩ := p
  let f (w : Tape t) := if h : P.hit w then use h.choose.1 else ∅
  have eq (b : B) (x : Interlace.Arc s a) : f (P.put (b,x))=use b := by
    have h : P.hit (P.put (b,x)) := ⟨(b,x),rfl⟩
    rw [show f (P.put (b,x)) = use h.choose.1 from dite_eq_left h]
    exact congrArg (fun z => use z.1) (P.put.injective h.choose_spec)
  have diff {w v : Tape t} {c : Color} {i : Fin t} (e : Switch w v c i) : w i≠v i := by
    rw [e.1,e.2.1]
    exact (show ∀ z : Color, z≠up z by decide) c
  refine ⟨f,?_,?_,?_,?_⟩
  · intro w
    unfold f
    split
    · exact card _
    simp
  · intro w v c i e d
    change P.badge w=P.badge v at d
    have a : P.hit w ↔ P.hit v := flag_eq _ _ (congrArg Prod.snd d)
    by_cases h : P.hit w
    · obtain ⟨⟨b,x⟩,rfl⟩ := h
      obtain ⟨⟨b',y⟩,rfl⟩ := a.mp ⟨(b,x),rfl⟩
      rw [P.value,P.value] at d
      have l : P.ink b=P.ink b' := congrArg Prod.fst d
      obtain ⟨rfl,_⟩ := P.read (x:=x) (y:=y) (c:=c) l ⟨i,e⟩
      rw [eq,eq]
    have z := mt a.mpr h
    simp [f,h,z]
  · intro w c i u
    change P.go w c i at u
    obtain ⟨v,⟨b,x,y,rfl,rfl,_⟩,e⟩ := u
    rw [eq]
    exact cover b x y i (diff e)
  intro w c i u
  change P.back w c i at u
  obtain ⟨v,⟨b,x,y,rfl,rfl,_⟩,e⟩ := u
  rw [eq]
  exact cover b x y i (diff e)

theorem compact_usual (t : ℕ) : (usual t).Compact t :=
  ⟨fun _ => univ,fun _ => by simp,fun _ _ => rfl,fun _ => mem_univ _,fun _ => mem_univ _⟩

def guardedRule {L : ℕ} {C : Type} {P : Interlace.Pack s a (Fin t) B C}
    (S : Interlace.Stencil L P) : Rule t := by
  refine ⟨S.go,S.back,S.badge,S.lost,S.can_go.trans S.can_back.symm,
    fun h => P.site_go h.1,fun h => P.site_back h.1,
    fun h k => P.go_once h.1 k.1,fun h k => P.back_once h.1 k.1,
    fun e => S.opposite e,fun e b => S.paid e b,?_,?_⟩
  · intro w v c i j e a lt d
    exact (lt.ne (congrArg Fin.val (S.restricted e a d).symm)).elim
  intro w c
  simp [Interlace.Stencil.lost,S.can_go]

def toCharge (u : Color × Color) : Charge := (fun _ => u.1,u.2)

theorem toCharge_inj : Function.Injective toCharge :=
  fun _ _ h => Prod.ext (congrFun (congrArg (fun z : Charge => z.1) h) 0) (congrArg (fun z : Charge => z.2) h)

section
variable {I : Type} [Fintype I] {r : ℕ} [NeZero r]
variable (A : Interlace.Bypass.Chart I m) (f : Fin t ≃ Fin r × I)

def bypassRule : Rule t := by
  refine ⟨A.go f,A.backAt f,toCharge ∘ A.code f,A.lost f,A.go_iff f |>.trans (A.back_iff f).symm,
    fun h => h.2.choose_spec.1.1,fun h => h.2.choose_spec.1.2.1.trans (up_down _),
    fun h k => A.go_once f h k,fun h k => A.back_once f h k,
    fun e => A.opposite f e,fun e b => congrArg toCharge (A.funded f e b),?_,?_⟩
  · intro w v c i j e a lt d
    exact (lt.ne (congrArg Fin.val (A.restricted f e a (toCharge_inj d)).symm)).elim
  intro w c
  simp [Interlace.Bypass.Chart.lost,A.go_iff f]

theorem bypassCompact : (bypassRule A f).Compact m :=
  ⟨A.use f,A.size f,fun p q => A.guard f p (toCharge_inj q),
    fun h => A.hook f h,fun h => A.raised f h⟩

end

theorem from_supply {s L z : ℕ} {T : Type} [Fintype T]
    (good : Interlace.Mosaic.Lottery.supplied T s)
    (pos : 3<s) (shift : L=s-3)
    (u : L*2 ≤ 2^128) (cost : 7*z ≤ 400*L)
    (e : t=2^39*s^3*128*(Fintype.card T+9)) :
    ∃ R : Rule t, (∀ c, (R.lost c).card*z ≤ 200*3^t) ∧ R.Compact (s+9) := by
  obtain ⟨A,d,b⟩ := good
  let k := 2^39*s^3
  have kp : 0<k := by unfold k; positivity
  have : NeZero (k*128) := ⟨(Nat.mul_pos kp (by decide : 0<(128:ℕ))).ne'⟩
  have pc : Fintype.card Interlace.Bypass.Pad=9 := by simp [Interlace.Bypass.Pad,Color]
  let f : Fin t ≃ Fin (k*128) × (T ⊕ Interlace.Bypass.Pad) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,pc]; exact e)
  refine ⟨bypassRule A f,fun c => ?_,bypassCompact A f⟩
  subst L
  change (A.lost f c).card*z ≤ 200*3^t
  refine A.precise (q:=128) (k:=k) (L:=s-3) f kp u (by omega) cost ?_ c ?_
  · convert d using 3
  · convert b c using 3

set_option exponentiation.threshold 3000 in
theorem special (e : t=Interlace.size) :
    ∃ R : Rule t, sharp R ∧ R.Compact (2^75+9) := by
  let s := 2^75
  have pos : 3<s := by decide
  have : NeZero s := ⟨by decide⟩
  apply from_supply (s:=s) (L:=s-3) (T:=Fin s × Fin s)
    (Interlace.Mosaic.Lottery.supply (by decide) (by decide)) pos rfl (by decide) (by decide)
  rw [Fintype.card_prod,Fintype.card_fin]
  exact e


def rule (t : ℕ) := if e : t=Interlace.size then (special e).choose else usual t

theorem accurate : sharp (rule Interlace.size) := by
  rw [rule,dite_eq_left rfl]
  exact (special rfl).choose_spec.1

def width (t : ℕ) := if t=Interlace.size then 2^75+9 else t

theorem limit_le (t : ℕ) : width t ≤ t := by
  unfold width
  split
  · rename_i e
    rw [e]
    decide
  exact le_rfl

theorem support (t : ℕ) : (rule t).Compact (width t) := by
  by_cases e : t=Interlace.size
  · rw [rule,dite_eq_left e,width,ite_eq_left e]
    exact (special e).choose_spec.2
  rw [rule,dite_eq_right e,width,ite_eq_right e]
  exact compact_usual _

def watch (w : Tape t) := (support t).choose w

theorem count_watch (w : Tape t) : (watch w).card ≤ width t := (support t).choose_spec.1 w
theorem watch_stable (e : Switch w v c i) (d : (rule t).stamp w=(rule t).stamp v) :
    watch w=watch v := (support t).choose_spec.2.1 e d
theorem watched_L (e : (rule t).forward w c i) : i∈watch w :=
  (support t).choose_spec.2.2.1 e
theorem watched_R (e : (rule t).reverse w c i) : i∈watch w :=
  (support t).choose_spec.2.2.2 e

theorem other (m : ℕ) : rule (3*2^m) = usual (3*2^m) := by
  have e : 3*2^m≠Interlace.size := by
    intro q
    exact Interlace.no_three (q ▸ dvd_mul_right _ _)
  exact dite_eq_right e

def L (w : Tape t) (c : Color) (i : Fin t) := (rule t).forward w c i
def R (w : Tape t) (c : Color) (i : Fin t) := (rule t).reverse w c i
def checksum (w : Tape t) := (rule t).stamp w
def loss (t : ℕ) := (rule t).lost

theorem L.color (h : L w c i) : w i=c := (rule t).shade h
theorem R.color (h : R w c i) : w i=c := (rule t).hue h
theorem L.unique (a : L w c i) (b : L w c j) : i=j := (rule t).unique a b
theorem R.unique (a : R w c i) (b : R w c j) : i=j := (rule t).once a b

theorem paid (e : Switch w v c i) (a : L w c i) : checksum w=checksum v :=
  (rule t).paid e a

theorem chosen (e : Switch w v c i) : L w c i ↔ R v (up c) i := (rule t).opposite e
theorem exists_iff : (∃ i, L w c i) ↔ ∃ i, R w c i := (rule t).same
theorem loss_iff : w∈loss t c ↔ ¬∃ i, L w c i := (rule t).skipped

theorem timely (e : Switch w v c i) (a : R v (up c) j) (d : j.val<i.val)
    (u : checksum w=checksum v) : ∃ k, L w c k ∧ k.val<i.val := (rule t).time e a d u

theorem small_prob (K : ℕ) :
    ∃ t, 0<t ∧ ∀ c : Color, (loss t c).card*3^K < 3^t := by
  let m := 120*3^K+1
  let t := 3*2^m
  refine ⟨t, by unfold t; positivity,fun c => ?_⟩
  have a := failure_bound t m le_rfl c
  have h : loss t c=missed t c := by rw [loss,show rule t=usual t from other m];rfl
  rw [h]
  by_contra! he
  have pos : 0 < (missed t c).card := by
    by_contra! bad
    rw [Nat.le_zero.mp bad,zero_mul] at he
    exact (show 0 < 3^t by positivity).not_ge he
  unfold m at a
  nlinarith

end
end Triad.Cylinder
