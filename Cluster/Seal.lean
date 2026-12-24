import Triad.AffineView
import Triad.Action

/-! Charge a single checksum for the whole display. Each legal move
affects only one block. The finite support is fixed by the allocation
of raw gaps. Charges use the current fixed mask and flags. -/
namespace Barrier.Lift.Plot
noncomputable section
open Triad Gap Finset Timeline.Job
open scoped Classical

variable {α U : Type} {s t g : ℕ} {P : Plot U g s t}
  {f : Flags g} {r w : Patch U s t} {a : Fin g}
  {z : Box} {u : U} {i : Site s t} {l : Block s} {k : Fin t}
  {tag : α → Tag s} {v : Local α g} {X Y : Stack (Extra α s) U s t}

def Paid (P : Plot U g s t) (f : Flags g) (M : Mask g) (tag : α → Tag s) (r : Patch U s t) (X Y : Stack (Extra α s) U s t) :=
  pigment (extendTags tag) ((P.panel f M r.1).enabled r.2.1) (X.board r.1 r.2.1) r.2.2.1 =
  pigment (extendTags tag) ((P.panel f M r.1).enabled r.2.1) (Y.board r.1 r.2.1) r.2.2.1

def address (r : Patch U s t) : Box × U × Block s := (r.1,r.2.1,r.2.2.1)

def bag (P : Plot U g s t) : Finset (Box × U × Block s) :=
  univ.biUnion fun a : Fin g => if h : ∃ r, a ∈ P.raw r then univ.image (fun l : Block s => (h.choose.1,h.choose.2.1,l)) else ∅

theorem pick.mem_bag (p : P.pick f r a) : address r ∈ P.bag := by
  have q : ∃ w, a ∈ P.raw w := ⟨r,p.raw⟩
  apply mem_biUnion.mpr
  refine ⟨a,mem_univ _,?_⟩
  rw [dite_eq_left q]
  have e := P.disjoint _ _ _ q.choose_spec p.raw
  refine mem_image.mpr ⟨r.2.2.1,mem_univ _,?_⟩
  have y := congrArg Prod.fst e
  change q.choose.1 = r.1 at y
  have z := congrArg (fun u => u.2.1) e
  change q.choose.2.1 = r.2.1 at z
  rw [y,z]
  rfl

def tintBlock (P : Plot U g s t) (f : Flags g) (M : Mask g) (tag : α → Tag s) (X : Stack (Extra α s) U s t)
    (b : Box × U × Block s) : Cylinder.Banks.Receipt :=
  pigment (extendTags tag) ((P.panel f M b.1).enabled b.2.1) (X.board b.1 b.2.1) b.2.2

def inkSum (P : Plot U g s t) (f : Flags g) (M : Mask g) (tag : α → Tag s) (X : Stack (Extra α s) U s t) :=
  ∑ b ∈ P.bag, tintBlock P f M tag X b

def invoice (P : Plot U g s t) (tag : α → Tag s) (M : Mask g) (v : Local α g) :=
  P.inkSum (P.flags tag v.W) M tag (P.data tag v 0)

theorem invoice_eq (P : Plot U g s t) (tag : α → Tag s) (M : Mask g) (v : Local α g) (L : Marker.Lights) :
    P.invoice tag M v = P.inkSum (P.flags tag v.W) M tag (P.data tag v L) := rfl

theorem Change.off_site (d : Change r X Y) (m : w≠r) :
    Y.pair w.1 w.2.1 w.2.2=X.pair w.1 w.2.1 w.2.2 := by
  obtain ⟨z,u,i⟩ := r
  obtain ⟨b,v,l⟩ := w
  rw [d]
  change (X.plain z u i).pair b v l=_
  by_cases e : b=z
  · subst b
    by_cases h : v=u
    · subst v
      have ne : l≠i := by intro w;apply m;rw [w]
      simp [Stack.plain,Stack.turn,ne]
    simp [Stack.plain,Stack.turn,h]
  simp [Stack.plain,Stack.turn,e]

theorem Change.away (P : Plot U g s t) (f : Flags g) (M : Mask g) (d : Change r X Y) (b : Box × U × Block s) (h : b ≠ address r) :
    tintBlock P f M tag Y b = tintBlock P f M tag X b := by
  unfold tintBlock pigment
  apply congrArg (Cylinder.Banks.bill _)
  apply congrArg flipTape
  funext k
  have ne : (b.1,b.2.1,b.2.2,k) ≠ r := fun e => h (congrArg address e)
  have eq := d.off_site ne
  change Y.pair b.1 b.2.1 (b.2.2,k) = X.pair b.1 b.2.1 (b.2.2,k) at eq
  simp only [Board.digit,Board.front,Stack.board,eq]

theorem Change.ledger (M : Mask g) (d : Change r X Y) (p : P.pick f r a) :
    P.inkSum f M tag X = P.inkSum f M tag Y ↔ Paid P f M tag r X Y := by
  have diff : ∑ b ∈ P.bag.erase (address r), tintBlock P f M tag Y b =
      ∑ b ∈ P.bag.erase (address r), tintBlock P f M tag X b :=
    sum_congr rfl fun b k => d.away P f M b (mem_erase.mp k).1
  unfold inkSum
  rw [← sum_erase_add _ _ p.mem_bag,← sum_erase_add _ (tintBlock P f M tag Y) p.mem_bag,
    diff,add_right_inj]
  rfl

end
end Barrier.Lift.Plot
