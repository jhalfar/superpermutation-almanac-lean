import Mosaic.Tariff
import Mosaic.Touches

namespace Triad.Interlace.Mosaic
noncomputable section
open scoped Classical
open Finset
variable {s : ℕ} {I : Type}

abbrev FirstTag (s : ℕ) := (Fin s × Fin s) ⊕ Fin s × Color
abbrev NextTag (s : ℕ) := Fin s ⊕ (Color ⊕ Color)
abbrev ThreeCode (s : ℕ) := FirstTag s × NextTag s × (Fin s → Color)

def firstTag (u v : Slot s) : FirstTag s :=
  if v.1=u.1 then .inr (u.1,v.2 v.1) else .inl (u.1,v.1)

def nextTag (u v w : Slot s) : NextTag s :=
  if w.1=u.1 then .inr (.inl (w.2 w.1))
  else if w.1=v.1 then .inr (.inr (w.2 w.1)) else .inl w.1

def bits (u v w : Slot s) (j : Fin s) : Color :=
  if j=u.1 then u.2 j else if j=v.1 then v.2 j else if j=w.1 then w.2 j else u.2 j

def three (u v w : Slot s) : ThreeCode s := (firstTag u v,nextTag u v w,bits u v w)

def pairSlot : FirstTag s → Fin s × Fin s
  | .inl p => p
  | .inr p => (p.1,p.1)

def thirdSlot (a b : Fin s) : NextTag s → Fin s
  | .inl j => j
  | .inr (.inl _) => a
  | .inr (.inr _) => b

theorem pair_slots (u v : Slot s) : pairSlot (firstTag u v)=(u.1,v.1) := by
  by_cases a : v.1=u.1 <;> simp [firstTag,a,pairSlot]

theorem third_slot (u v w : Slot s) :
    thirdSlot u.1 v.1 (nextTag u v w) = w.1 := by
  unfold nextTag
  split
  · exact Eq.symm (by assumption)
  split
  · exact Eq.symm (by assumption)
  rfl

variable {u v w a b d : Slot s}

theorem three_slots (p : three u v w=three a b d) : u.1=a.1 ∧ v.1=b.1 ∧ w.1=d.1 := by
  obtain ⟨f,g⟩ := Prod.mk.inj p
  have t := congrArg pairSlot f
  rw [pair_slots,pair_slots] at t
  obtain ⟨h,k⟩ := Prod.mk.inj t
  refine ⟨h,k,?_⟩
  rw [←third_slot u v w,←third_slot a b d,h,k,(Prod.mk.inj g).1]

theorem three_starts (p : three u v w=three a b d) :
    u.2 u.1=a.2 u.1 ∧ v.2 v.1=b.2 v.1 ∧ w.2 w.1=d.2 w.1 := by
  obtain ⟨h,k,l⟩ := three_slots p
  obtain ⟨t,m⟩ := Prod.mk.inj p
  obtain ⟨f,g⟩ := Prod.mk.inj m
  refine ⟨?_,?_,?_⟩
  · simpa only [bits,←h,ite_true] using congrFun g u.1
  · by_cases q : v.1=u.1
    · simpa [firstTag,←h,←k,q] using t
    simpa [bits,←h,←k,q] using congrFun g v.1
  by_cases q : w.1=u.1
  · simpa [nextTag,←h,←k,←l,q] using f
  by_cases r : w.1=v.1
  · have nr : v.1≠u.1 := fun e => q (r.trans e)
    simpa [nextTag,←h,←k,←l,nr,r] using f
  simpa [bits,←h,←k,←l,q,r] using congrFun g w.1

theorem three_at {x y z t : Color} {j : Fin s}
    (p : three u v w=three a b d)
    (e : place u x j=place v y j) (f : place u z j=place w t j)
    (g : place a x j=place b y j) (h : place a z j=place d t j) :
    u.2 j=a.2 j ∧ v.2 j=b.2 j ∧ w.2 j=d.2 j := by
  obtain ⟨i,k,l⟩ := three_slots p
  obtain ⟨o,q,r⟩ := three_starts p
  have n := congrFun (Prod.mk.inj (Prod.mk.inj p).2).2 j
  simp only [place,bits,←i,←k,←l] at e f g h n
  have a1 : u.2 j=a.2 j := by
    by_cases c : j=u.1
    · exact c.symm ▸ o
    by_cases m : j=v.1
    · simp only [ite_eq_right c,ite_eq_left m] at e g
      exact e.trans g.symm
    by_cases w1 : j=w.1
    · simp only [ite_eq_right c,ite_eq_left w1] at f h
      exact f.trans h.symm
    simpa [c,m,w1] using n
  refine ⟨a1,?_,?_⟩
  · by_cases m : j=v.1
    · exact m.symm ▸ q
    simp only [ite_eq_right m,a1] at e g
    exact e.symm.trans g
  by_cases w1 : j=w.1
  · exact w1.symm ▸ r
  simp only [ite_eq_right w1,a1] at f h
  exact f.symm.trans h

theorem three_size :
    Fintype.card (ThreeCode s)=(s*s+3*s)*((s+6)*3^s) := by
  simp only [ThreeCode,FirstTag,NextTag,Fintype.card_prod,Fintype.card_sum,Fintype.card_fun,
    Fintype.card_fin,Color]
  ring

theorem three_scale (g : 16 ∣ s) :
    Fintype.card (ThreeCode s)^s * (3^(s*s))^2 ≤ 32768*((s*3^s)^s)^3 := by
  have t : Fintype.card (ThreeCode s) ≤ (s+3)^3*3^s := by
    rw [three_size]
    have z : s*(s+6) ≤ (s+3)^2 := by rw [show (s+3)^2=s*(s+6)+9 by ring];omega
    exact le_trans (le_of_eq (by ring : (s*s+3*s)*((s+6)*3^s)=(s+3)*(s*(s+6))*3^s)) (le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ z)) (le_of_eq (by ring)))
  have e := Nat.pow_le_pow_left (factor g) 3
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left t s)).trans
  rw [mul_pow,←pow_mul,mul_comm 3 s,pow_mul (s+3)]
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ e)).trans
  rw [mul_pow s (3^s),pow_mul 3 s s]
  exact le_of_eq (by ring)

abbrev TrioLayout (I : Type) (s : ℕ) := Layout I s × Layout I s × Layout I s
abbrev Spot (I : Type) (s : ℕ) := I × Fin s
abbrev Ink3 := Color × Color × Color

def take3 (p : TrioLayout I s) (j : Spot I s) : Ink3 :=
  ((p.1 j.1).2 j.2,(p.2.1 j.1).2 j.2,(p.2.2 j.1).2 j.2)

def slots3 (p : TrioLayout I s) (i : I) := three (p.1 i) (p.2.1 i) (p.2.2 i)

theorem restore3 {p q : TrioLayout I s}
    (a : slots3 p=slots3 q) (b : ∀ j, take3 p j=take3 q j) : p=q := by
  refine Prod.ext (funext fun i => Prod.ext (three_slots (congrFun a i)).1 ?_) ?_
  · exact funext fun j => congrArg Prod.fst (b (i,j))
  refine Prod.ext (funext fun i => Prod.ext (three_slots (congrFun a i)).2.1 ?_) (funext fun i => Prod.ext (three_slots (congrFun a i)).2.2 ?_)
  · exact funext fun j => congrArg (fun z : Ink3 => z.2.1) (b (i,j))
  exact funext fun j => congrArg (fun z : Ink3 => z.2.2) (b (i,j))

variable (F : Faithful s 1 I) (x z : Arc s 1)

def pair3 (p : TrioLayout I s) := touched F p.1 p.2.1 x ∧ touched F p.1 p.2.2 z
abbrev List3 := {p // pair3 F x z p}
abbrev Ticket3 (I : Type) (s : ℕ) := Arc s 1 × Arc s 1 × Spot I s × Spot I s × Ink3 × Ink3 × (I → ThreeCode s)

def ticket3 (p : List3 F x z) : Ticket3 I s :=
  let j := p.property.1.choose_spec.choose
  let k := p.property.2.choose_spec.choose
  (p.property.1.choose,p.property.2.choose,j,k,take3 p.val j,take3 p.val k,slots3 p.val)

theorem ticket3_inj : Function.Injective (ticket3 F x z) := by
  intro p q e
  have a : p.property.1.choose=q.property.1.choose := (Prod.mk.inj e).1
  have b : p.property.2.choose=q.property.2.choose := (Prod.mk.inj (Prod.mk.inj e).2).1
  have j : p.property.1.choose_spec.choose=q.property.1.choose_spec.choose := congrArg (fun z : Ticket3 I s => z.2.2.1) e
  have k : p.property.2.choose_spec.choose=q.property.2.choose_spec.choose := congrArg (fun z : Ticket3 I s => z.2.2.2.1) e
  have t : slots3 p.val=slots3 q.val := congrArg (fun z : Ticket3 I s => z.2.2.2.2.2.2) e
  refine Subtype.ext (restore3 t ?_)
  intro l
  by_cases d : l=p.property.1.choose_spec.choose
  · have g : take3 p.val p.property.1.choose_spec.choose = take3 q.val q.property.1.choose_spec.choose :=
      congrArg (fun z : Ticket3 I s => z.2.2.2.2.1) e
    rw [←j] at g
    exact d.symm ▸ g
  by_cases r : l=p.property.2.choose_spec.choose
  · have g : take3 p.val p.property.2.choose_spec.choose = take3 q.val q.property.2.choose_spec.choose :=
      congrArg (fun z : Ticket3 I s => z.2.2.2.2.2.1) e
    rw [←k] at g
    exact r.symm ▸ g
  have e1 := p.property.1.choose_spec.choose_spec l d
  have e2 := p.property.2.choose_spec.choose_spec l r
  rw [a] at e1
  rw [b] at e2
  have g := three_at (x:=F.word x l.1) (y:=F.word q.property.1.choose l.1)
    (z:=F.word z l.1) (t:=F.word q.property.2.choose l.1) (j:=l.2)
    (congrFun t l.1) e1 e2 (q.property.1.choose_spec.choose_spec l (j ▸ d))
    (q.property.2.choose_spec.choose_spec l (k ▸ r))
  exact Prod.ext g.1 (Prod.ext g.2.1 g.2.2)

variable [Fintype I]

theorem bound3 (l : Fintype.card I=s) (g : 16 ∣ s) :
    Fintype.card (List3 F x z) * (3^(s*s))^2 ≤
      32768 * 729 * Fintype.card (Arc s 1)^2 * s^4 * Fintype.card (Layout I s)^3 := by
  have p := Fintype.card_le_of_injective _ (ticket3_inj F x z)
  have e : Fintype.card (Ticket3 I s)=Fintype.card (Arc s 1)^2*s^4*729*Fintype.card (ThreeCode s)^s := by
    simp only [Ticket3,Spot,Ink3,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,l,Color]
    ring
  apply (Nat.mul_le_mul_right _ (p.trans_eq e)).trans
  rw [Nat.mul_assoc,volume l]
  exact (Nat.mul_le_mul_left _ (three_scale g)).trans_eq (by ring)

end
end Triad.Interlace.Mosaic
