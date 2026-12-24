-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.Panel

/-! The watched sites are unchanged by every paid turn. -/
namespace Barrier
noncomputable section
open Triad

variable {α : Type*} {s t : ℕ}
  (tag : α → Tag s) (A : Permit s t) (B : Board α s t)

def boardMask : Settings s t := A.settings (tag B.mobile)
def readBoard : Section s t := ⟨tag B.mobile,B.path tag,boardMask tag A B⟩

def emit (a : Site s t) :=
  key (tag B.mobile) a.1.level=a.1 ∧ (readBoard tag A B).out (coord a)

def takeIn (a : Site s t) :=
  key (tag B.mobile) a.1.level=a.1 ∧ (readBoard tag A B).back (coord a)

variable {tag A B} {a b : Site s t}

theorem emit.live (e : emit tag A B a) : A a.1 := by
  have u : A (key (tag B.mobile) a.1.level) := e.2.2.1
  rwa [e.1] at u

theorem emit.clear (e : emit tag A B a) : A.safe a.1 a.2 := by
  have t := e.2.2.2.safe
  change A.safe (key (tag B.mobile) a.1.level) a.2 at t
  rwa [e.1] at t

theorem takeIn.live (e : takeIn tag A B a) : A a.1 := by
  have u : A (key (tag B.mobile) a.1.level) := e.2.2.1
  rwa [e.1] at u

theorem emit.unique (e : emit tag A B a) (f : emit tag A B b) : a=b :=
  (site_eq e.1).symm.trans ((congrArg _ (outgoing.unique e.2 f.2)).trans (site_eq f.1))

theorem takeIn.unique (e : takeIn tag A B a) (f : takeIn tag A B b) : a=b :=
  (site_eq e.1).symm.trans ((congrArg _ (incoming.unique e.2 f.2)).trans (site_eq f.1))

theorem emit.color (e : emit tag A B a) : tag B.mobile a.1.level = B.digit tag a := by
  have z := e.2.2.2.color
  change opp (B.digit tag (atSlot (tag B.mobile) (coord a))) = opp (tag B.mobile a.1.level) at z
  rw [site_eq e.1] at z
  simpa only [opp_opp] using congrArg opp z.symm

theorem takeIn.color (e : takeIn tag A B a) : tag B.mobile a.1.level = B.digit tag a := by
  have z := e.2.2.2.color
  change opp (B.digit tag (atSlot (tag B.mobile) (coord a))) = opp (tag B.mobile a.1.level) at z
  rw [site_eq e.1] at z
  simpa only [opp_opp] using congrArg opp z.symm

theorem common_mask (h : B.Ready tag) (d : (B.spin a).Ready tag)
    {l : Fin s} (le : l≤a.1.level) :
    boardMask tag A B l = boardMask tag A (B.spin a) l := by
  have t := Board.jump_of_spin h d
  have eq : key (tag B.mobile) l = key (tag (B.spin a).mobile) l :=
    key_eq _ (fun j hj => (t.past j (lt_of_lt_of_le hj le)).2)
  unfold boardMask Permit.settings
  rw [eq]

theorem emit.spin (r : B.Ready tag) (e : emit tag A B a) :
    (B.spin a).Ready tag ∧ takeIn tag A (B.spin a) a := by
  have d := Board.ready_spin r e.1 e.color
  exact ⟨d,(r a).1,
    (inverse_choice (Board.jump_of_spin r d) (fun _ l => common_mask r d l)).mp e.2⟩

theorem takeIn.undo (r : B.Ready tag) (e : takeIn tag A B a) :
    (B.unspin a).Ready tag ∧ emit tag A (B.unspin a) a := by
  have d := Board.ready_unspin r e.1 e.color
  have z : ((B.unspin a).spin a).Ready tag := by simpa using r
  have back : takeIn tag A ((B.unspin a).spin a) a := by simpa using e
  refine ⟨d,(Board.preconditions d z).1,
    (inverse_choice (Board.jump_of_spin d z) (fun _ l => common_mask d z l)).mpr ?_⟩
  rw [Board.unspin_spin]
  exact e.2

theorem emits_iff : (∃ a, emit tag A B a) ↔ ∃ i, (readBoard tag A B).out i := by
  constructor
  · rintro ⟨a,_,e⟩
    exact ⟨_,e⟩
  rintro ⟨i,e⟩
  exact ⟨atSlot (tag B.mobile) i,rfl,e⟩

theorem takes_iff : (∃ a, takeIn tag A B a) ↔ ∃ i, (readBoard tag A B).back i := by
  constructor
  · rintro ⟨a,_,e⟩
    exact ⟨_,e⟩
  rintro ⟨i,e⟩
  exact ⟨atSlot (tag B.mobile) i,rfl,e⟩

theorem reverse_domain : (∃ a, emit tag A B a) ↔ ∃ a, takeIn tag A B a :=
  emits_iff.trans (same_domain.trans takes_iff.symm)

def pigment (tag : α → Tag s) (A : Permit s t) (B : Board α s t) (l : Block s) :=
  Cylinder.Banks.bill (A.safe l) (flipTape fun j => B.digit tag (l,j))

theorem showInk (A : Permit s t) (h : key (tag B.mobile) a.1.level=a.1) :
    Cylinder.Banks.bill (A.safe a.1) (invPath (B.path tag) (coord a).1) = pigment tag A B a.1 := by
  change Cylinder.Banks.bill _ (flipTape fun j => B.digit tag (key (tag B.mobile) a.1.level,j)) = _
  rw [h]
  rfl

theorem billed {D : Board α s t} (h : key (tag B.mobile) a.1.level=a.1)
    (q : key (tag D.mobile) a.1.level=a.1) :
    Cylinder.Banks.bill (boardMask tag A B (coord a).1).2 (invPath (B.path tag) (coord a).1) =
    Cylinder.Banks.bill (boardMask tag A B (coord a).1).2 (invPath (D.path tag) (coord a).1)
      ↔ pigment tag A B a.1 = pigment tag A D a.1 := by
  have eq : (boardMask tag A B (coord a).1).2=A.safe a.1 := congrArg A.safe h
  rw [eq,showInk A h,showInk A q]

theorem common_mask_of_bill (h : B.Ready tag) (d : (B.spin a).Ready tag)
    (_bill : pigment tag A B a.1 = pigment tag A (B.spin a) a.1)
    {l : Fin s} (le : l≤a.1.level) :
    boardMask tag A B l = boardMask tag A (B.spin a) l :=
  common_mask h d le

theorem emit.paid (r : B.Ready tag) (e : emit tag A B a) :
    pigment tag A B a.1 = pigment tag A (B.spin a) a.1 := by
  have p := e.spin r
  exact (billed (a:=a) (A:=A) e.1 p.2.1).mp (outgoing.paid (Board.jump_of_spin r p.1) e.2)

end
end Barrier
