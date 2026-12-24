import Triad.Header

/-! A short header for a clock that always moves one step.
The first six bits encode the reflected Gray word, complemented
on odd ticks. The seventh records that parity. A tick changes
six of the seven bits. The changing positions identify its source.
A final trit orients the two parked phases. -/

namespace Barrier.Marker
noncomputable section
open Ledger

def stripe (t i : ℕ) : Bool :=
  let d := t / 2^i
  (d + d / 2 + t) % 2 == 1

def ink (b : Bool) : Digit := if b then 1 else 0

-- Of two distinct times at least one differing bit changes on that tick.
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
theorem stripes : ∀ a x : Fin 64, a ≠ x → ∃ j : Fin 7,
    stripe a j ≠ stripe x j ∧ stripe a j ≠ stripe ((a.val+1)%64) j := by
  decide +kernel

theorem pale : ∀ b : Fin 64, ∃ j : Fin 7, stripe b j = false := by
  decide +kernel

theorem ink_eq : ∀ a b : Bool, ink a=ink b → a=b := by decide

theorem ink_diff : ∀ a b x y : Bool, a≠b →
    ink y-ink x=ink b-ink a → a=x := by decide

theorem inverse : ∀ a b : Digit, a≠b → a-b≠b-a := by decide

def pigment (k : ℕ) : Digit := if k=0 then 2 else ↑(k%2)

def compact (z p : Label) : Digit :=
  if p.1=0 ∧ p.2<8 then
    if p.2<7 then ink (stripe z.1 p.2) else pigment z.2
  else 0

def blank (p : Label) : Digit := if p.1=0 ∧ p.2<7 then 1 else 0

theorem compact_bit (z : Label) (j : Fin 7) :
    compact z (0,j) = ink (stripe z.1 j) := by
  have h := j.isLt
  simp only [compact,and_self,ite_true,h,show j.val<8 by omega]

theorem compact_last (z : Label) : compact z (0,7) = pigment z.2 := by
  simp [compact]

theorem blank_ne (a b : Label) (h : b.1<64) :
    compact b-compact a≠blank := by
  intro r
  obtain ⟨j,k⟩ := pale ⟨b.1,h⟩
  have y := congrFun r (0,j.val)
  change stripe b.1 j = false at k
  rw [Pi.sub_apply,compact_bit,compact_bit,k] at y
  have g : blank (0,j) = 1 := by simp [blank,j.isLt]
  rw [g] at y
  cases t : stripe a.1 j <;> rw [t] at y <;> revert y <;> decide

theorem compact_time {a x : Label} (ha : a.1<64) (hx : x.1<64)
    (e : compact x=compact a) : x.1=a.1 := by
  by_contra v
  obtain ⟨j,ne,_⟩ := stripes ⟨a.1,ha⟩ ⟨x.1,hx⟩
    (fun q => v (congrArg Fin.val q.symm))
  have p := congrFun e.symm (0,j.val)
  rw [compact_bit,compact_bit] at p
  exact ne (ink_eq _ _ p)

theorem compact_times {a b x y : Face} (h : b.time=a.time+1)
    (e : compact y.label-compact x.label=compact b.label-compact a.label) :
    x.label.1=a.label.1 ∧ y.label.1=b.label.1 := by
  have lo (p : Face) : p.label.1<64 := Nat.mod_lt _ (by decide)
  have ex : x.label.1=a.label.1 := by
    by_contra v
    obtain ⟨j,ne,m⟩ := stripes ⟨a.label.1,lo a⟩ ⟨x.label.1,lo x⟩
      (fun q => v (congrArg Fin.val q.symm))
    have p := congrFun e (0,j.val)
    simp only [Pi.sub_apply,compact_bit] at p
    have r : b.label.1=(a.label.1+1)%64 := by
      unfold Face.label
      simp only [h]
      omega
    rw [r] at p
    exact ne (ink_diff _ _ _ _ m p)
  refine ⟨ex,?_⟩
  by_contra v
  obtain ⟨j,ne,_⟩ := stripes ⟨b.label.1,lo b⟩ ⟨y.label.1,lo y⟩
    (fun q => v (congrArg Fin.val q.symm))
  have p := congrFun e (0,j.val)
  simp only [Pi.sub_apply,compact_bit,ex,sub_left_inj] at p
  exact ne (ink_eq _ _ p.symm)

theorem compact_pair {S : Type*} (x y : Tag S) (a b : Face)
    (u v : Stream) (t : b.time=a.time+1) (c : pigment a.kind≠pigment b.kind)
    (h : compact y.face.label-compact x.face.label=compact b.label-compact a.label)
    (r : park y.face y.hidden-park x.face x.hidden=incAt a.phase u-incAt b.phase v) :
    x.face.label=a.label ∧ y.face.label=b.label := by
  obtain ⟨l,m⟩ := compact_times t h
  have p := congrFun h (0,7)
  simp only [Pi.sub_apply,compact_last] at p
  change pigment y.face.kind-pigment x.face.kind=pigment b.kind-pigment a.kind at p
  have q : pigment x.face.kind≠pigment y.face.kind := by
    intro z
    rw [z,sub_self] at p
    exact c (sub_eq_zero.mp p.symm).symm
  have xy : x.face.phase≠y.face.phase := by
    intro z
    exact q (congrArg pigment (congrArg Prod.fst z))
  have hx : x.face.phase=a.phase ∨ x.face.phase=b.phase := by
    by_contra! e
    have d := congrFun r x.face.phase
    simp only [Pi.sub_apply,park,incAt,ite_eq_right xy,ite_eq_right e.1,
      ite_eq_right e.2,ite_true,sub_zero] at d
    exact y.live _ d
  have hy : y.face.phase=a.phase ∨ y.face.phase=b.phase := by
    by_contra! e
    have d := congrFun r y.face.phase
    simp only [Pi.sub_apply,park,incAt,ite_eq_right xy.symm,ite_eq_right e.1,
      ite_eq_right e.2,ite_true,sub_zero,zero_sub,neg_eq_zero] at d
    exact x.live _ d
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact False.elim (xy (hx.trans hy.symm))
  · exact ⟨Prod.ext l (congrArg Prod.fst hx),Prod.ext m (congrArg Prod.fst hy)⟩
  · have s : x.face.kind=b.kind := congrArg Prod.fst hx
    have w : y.face.kind=a.kind := congrArg Prod.fst hy
    rw [s,w] at p
    exact False.elim (inverse _ _ c p)
  · exact False.elim (xy (hx.trans hy.symm))

theorem pigment_iff (i j : ℕ) :
    pigment i=pigment j ↔ (if i=0 then 2 else i%2)=(if j=0 then 2 else j%2) := by
  have e (k : ℕ) : (pigment k).val=if k=0 then 2 else k%2 := by
    by_cases h : k=0
    · simp only [pigment,h,ite_true]
      decide
    simp only [pigment,ite_eq_right h,ZMod.val_natCast]
    omega
  constructor
  · intro l
    rw [← e i,← e j,l]
  intro l
  exact ZMod.val_injective 3 (by rw [e,e,l])

end
end Barrier.Marker
