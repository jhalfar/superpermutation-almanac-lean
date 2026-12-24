-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.Physical
import Triad.Replicas

/-! The matched and skipped depths in one physical section. The two
directions are interchanged after reflecting the three colors. -/
namespace Barrier
open Triad
noncomputable section

def opp (c : Color) : Color := 0-c

@[simp] theorem opp_opp (c : Color) : opp (opp c) = c := by decide +revert

theorem reflected (c : Color) : opp c = up (opp (up c)) := by decide +revert

def invTag {s : ℕ} (x : Tag s) : Tag s := fun l => opp (x l)
def flipTape {t : ℕ} (w : Tape t) : Tape t := fun j => opp (w j)
def invPath {s t : ℕ} (w : Path s t) : Path s t := fun l => flipTape (w l)

variable {s t : ℕ} {x y : Tag s} {w v : Path s t} {i j : Slot s t}

theorem reflect_jump (e : Jump w x v y i) :
    Jump (invPath v) (invTag y) (invPath w) (invTag x) i := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro l lt
    obtain ⟨p,d⟩ := e.past _ lt
    simp only [invPath,invTag,p,d,and_self]
  · simp only [invTag,e.digit]
    exact reflected _
  · simp only [invTag,invPath,flipTape,e.digit,e.edge.2.1]
  · simp only [invTag,invPath,flipTape,e.digit,e.edge.1]
    exact reflected _
  · intro k ne
    simp only [invPath,flipTape,e.edge.2.2 _ ne]

abbrev Mask (s : ℕ) := Fin s → Prop

abbrev Settings (s t : ℕ) := Fin s → Prop × Cylinder.Banks.Guard t

def active (M : Settings s t) (w : Path s t) (x : Tag s) (l : Fin s) :=
  ∃ k, Cylinder.Banks.Forward (M l).2 (invPath w l) (invTag x l) k

theorem active_iff {M : Settings s t} {l : Fin s} :
    active M w x l ↔ ∃ k, Cylinder.Banks.Reverse (M l).2 (invPath w l) (invTag x l) k :=
  Cylinder.Banks.belongs

def prior (M : Settings s t) (w : Path s t) (x : Tag s) (l : Fin s) :=
  ∀ r, r < l → (M r).1 → ¬ active M w x r

def outgoing (M : Settings s t) (w : Path s t) (x : Tag s) (i : Slot s t) :=
  prior M w x i.1 ∧ (M i.1).1 ∧ Cylinder.Banks.Reverse (M i.1).2 (invPath w i.1) (invTag x i.1) i.2

def incoming (M : Settings s t) (w : Path s t) (x : Tag s) (i : Slot s t) :=
  prior M w x i.1 ∧ (M i.1).1 ∧ Cylinder.Banks.Forward (M i.1).2 (invPath w i.1) (invTag x i.1) i.2

variable {M N : Settings s t}

theorem same_domain :
    (∃ k, outgoing M w x k) ↔ ∃ k, incoming M w x k := by
  constructor
  · rintro ⟨k,p,m,a⟩
    obtain ⟨l,u⟩ := active_iff.mpr ⟨_,a⟩
    exact ⟨(k.1,l),p,m,u⟩
  · rintro ⟨k,p,m,a⟩
    obtain ⟨l,u⟩ := active_iff.mp ⟨_,a⟩
    exact ⟨(k.1,l),p,m,u⟩

theorem outgoing.unique (a : outgoing M w x i) (b : outgoing M w x j) : i=j := by
  have h : i.1 = j.1 := by
    rcases lt_trichotomy i.1 j.1 with l|l|l
    · exact (b.1 _ l a.2.1 (active_iff.mpr ⟨_,a.2.2⟩)).elim
    · exact l
    · exact (a.1 _ l b.2.1 (active_iff.mpr ⟨_,b.2.2⟩)).elim
  have c := a.2.2
  rw [h] at c
  exact Prod.ext h (c.unique b.2.2)

theorem incoming.unique (a : incoming M w x i) (b : incoming M w x j) : i=j := by
  have h : i.1 = j.1 := by
    rcases lt_trichotomy i.1 j.1 with l|l|l
    · exact (b.1 _ l a.2.1 ⟨_,a.2.2⟩).elim
    · exact l
    · exact (a.1 _ l b.2.1 ⟨_,b.2.2⟩).elim
  have c := a.2.2
  rw [h] at c
  exact Prod.ext h (c.unique b.2.2)

theorem prior_iff (e : Jump w x v y i) (mask : ∀ l, l ≤ i.1 → M l=N l)
    (l : Fin s) (le : l ≤ i.1) : prior M w x l ↔ prior N v y l := by
  unfold prior
  apply forall_congr'
  intro r
  apply forall_congr'
  intro lt
  have z := lt_of_lt_of_le lt le
  obtain ⟨p,q⟩ := e.past r z
  simp only [mask _ z.le,active,invPath,invTag,p,q]

theorem inverse_choice (e : Jump w x v y i) (mask : ∀ l, l ≤ i.1 → M l=N l) :
    outgoing M w x i ↔ incoming N v y i := by
  have u := reflect_jump e
  unfold outgoing incoming
  rw [prior_iff e mask _ le_rfl,mask _ le_rfl,Cylinder.Banks.invert u.edge,← u.digit]

theorem outgoing.paid (e : Jump w x v y i) (o : outgoing M w x i) :
    Cylinder.Banks.bill (M i.1).2 (invPath w i.1) = Cylinder.Banks.bill (M i.1).2 (invPath v i.1) := by
  have p := reflect_jump e
  have a := o.2.2
  rw [p.digit] at a
  exact (Cylinder.Banks.paid p.edge ((Cylinder.Banks.invert p.edge).mpr a)).symm

/-- Chronological order, allowing a skipped block at i. -/
theorem chronological (e : Jump w x v y i) (mask : ∀ l, l ≤ i.1 → M l=N l)
    (chosen : outgoing M w x j) (before : Earlier j i)
    (bill : Cylinder.Banks.bill (M i.1).2 (invPath w i.1) = Cylinder.Banks.bill (M i.1).2 (invPath v i.1)) :
    ∃ k, incoming N v y k ∧ Earlier k i := by
  rcases before with h|⟨h,l⟩
  · have f := chosen.2.2
    obtain ⟨p,q⟩ := e.past _ h
    simp only [invPath,invTag,p,q,mask _ h.le] at f
    obtain ⟨a,u⟩ := (active_iff (M:=N) (w:=v) (x:=y) (l:=j.1)).mpr ⟨_,f⟩
    exact ⟨(j.1,a),⟨(prior_iff e mask _ h.le).mp chosen.1,by rw [←mask _ h.le];exact chosen.2.1,u⟩,
      Or.inl h⟩
  · obtain ⟨d,m,u⟩ := chosen
    rw [h] at d m u
    have p := reflect_jump e
    rw [p.digit] at u
    obtain ⟨k,a,r⟩ := Cylinder.Banks.punctual p.edge u l bill.symm
    exact ⟨(i.1,k),⟨(prior_iff e mask _ le_rfl).mp d,by rw [←mask _ le_rfl];exact m,by rw [←mask _ le_rfl];exact a⟩,
      Or.inr ⟨rfl,r⟩⟩

end
end Barrier
