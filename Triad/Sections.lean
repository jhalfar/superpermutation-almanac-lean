-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.BatchMember

/-! One finite set of allowed vectors per box, independent of the
alphabet. Equal vectors are identified. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096
open Finset
variable {K : Arity} {c : Config} {d b : Width} {X Y : Badge}
  {i j k h r n m : ℕ} {p q : Job} {w v : Demand} {z : Box}

def ticketOf (z : Box) (e : Batch) : Ticket :=
  ⟨e.1%64,z.kind,z.level,z.child,e.2.1.1,e.2.2.1.1,e.2.1.2,e.2.2.1.2,
    e.2.2.2.page,deposit (e.1+62) e.2.2.2.page.retire e.2.2.2.amount⟩

def labelOf (e : Batch) : Tail.Label :=
  stamp e.1 e.2.1.1 e.2.2.1.1 e.2.1.2 e.2.2.1.2 e.2.2.2

theorem exact_ticket (e : TreeTransfer K c p h X Y w) :
    ticketOf (p.box h) (packet X Y w)=treeCode K p X w := by
  rw [packet,ticketOf]
  dsimp only
  rw [hidden,hidden,Badge.face,Badge.face,e.pre.1,e.post.1,e.latent,e.pre.2,tree_sign e]
  rfl

theorem exact_stamp (e : EndTransfer c i X Y w) :
    labelOf (packet X Y w)=finalCode c i X w := by
  rw [packet,labelOf]
  dsimp only
  rw [hidden,hidden,Badge.face,Badge.face,e.pre.1,e.post.1,e.latent,e.pre.2,e.post.2,e.count,e.light]
  rfl

-- A tree step's post-signature determines its entire return index.
def treeTerm (e : Batch) : ℕ := e.2.2.1.2.terminal

theorem tree_term (e : TreeTransfer K c p h X Y w) :
    treeTerm (packet X Y w)=(p.box h).terminal := by
  change Y.sign.terminal=_
  rw [e.post.2]
  rfl

def markBox (z : Box) (a : ℕ) := {z with terminal := a}

def marked (K : Arity) (c : Config) (d b : Width) (z : Box) :=
  let S := batches b z.height z.child
  (S.image (fun r => let x := markBox z (treeTerm r); (x,assign (stock K c) d x (ticketOf x r)))) ∪
  S.image (fun r => (markBox z 0,assignEnd (stock K c) d (z.kind-4) (labelOf r)))

def choices (K : Arity) (c : Config) (d b : Width) (z : Box) :=
  insert spare (((marked K c d b z).filter (fun t => t.1=z)).image Prod.snd)

def sections (K : Arity) (c : Config) (d b : Width) (z : Box) :=
  (choices K c d b z).filter (allowed (stock K c) d z)

theorem tree_member {s : Ticket} {u : Display} (a : Sized K c d b)
    (r : requested (stock K c) d z s u) : u∈choices K c d b z := by
  have f := r.value
  obtain ⟨p,h,X,Y,w,x,y,m,rfl,rfl,_⟩ := r
  have h' : X.place.level≤h := by
    rw [m.pre.1]
    have := m.lo
    change p.fromLevel≤h
    unfold fromLevel;split <;> omega
  have k : Y.place.level≤h := by
    rw [m.post.1]
    have := m.lo
    change p.toLevel≤h
    unfold toLevel;split <;> omega
  have t := batch_mem a x y h' k m.pay (tree_diagram m)
  refine mem_insert_of_mem (mem_image.mpr ⟨(p.box h,u),mem_filter.mpr ⟨?_,rfl⟩,rfl⟩)
  refine mem_union_left _ (mem_image.mpr ⟨packet X Y w,t,?_⟩)
  have z : markBox (p.box h) (treeTerm (packet X Y w))=p.box h := by rw [tree_term m];rfl
  dsimp only
  rw [z,exact_ticket m,f]

theorem tail_member {s : Tail.Label} {u : Display} (a : Sized K c d b)
    (r : counterRequest (stock K c) d i s u) : u∈choices K c d b (c.box i) := by
  have f := r.value
  obtain ⟨X,Y,w,x,y,m,rfl,_⟩ := r
  have h' : X.place.level≤c.H := by rw [m.pre.1];exact le_rfl
  have k : Y.place.level≤c.H := by rw [m.post.1];exact le_rfl
  have g : (c.box i).kind-4=i := Nat.add_sub_cancel_left 4 i
  have t := batch_mem a x y h' k m.pay (tail_diagram m (c.box i).child)
  refine mem_insert_of_mem (mem_image.mpr ⟨(c.box i,u),mem_filter.mpr ⟨?_,rfl⟩,rfl⟩)
  refine mem_union_right _ (mem_image.mpr ⟨packet X Y w,t,?_⟩)
  rw [g,exact_stamp m,f]
  rfl

theorem section_iff {u : Display} (a : Sized K c d b) :
    u∈sections K c d b z ↔ allowed (stock K c) d z u := by
  rw [sections,mem_filter,and_iff_right_iff_imp]
  rintro (rfl|⟨_,t⟩|⟨_,_,rfl,t⟩)
  · exact mem_insert_self _ _
  · exact tree_member a t
  exact tail_member a t

theorem section_bound (a : Sized K c d b) (l : z.height≤c.H) :
    (sections K c d b z).card≤3^(12*b z.height) := by
  have v := a.lower _ l
  have n := batches_card b _ z.child v
  apply le_trans (card_filter_le _ _)
  apply le_trans (card_insert_le _ _)
  have e := card_image_le (s:=(marked K c d b z).filter (fun t => t.1=z)) (f:=Prod.snd)
  apply le_trans (Nat.add_le_add_right (e.trans (card_filter_le _ _)) 1)
  unfold marked
  dsimp only
  refine le_trans (Nat.add_le_add_right ((card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans n) (card_image_le.trans n))) 1) ?_
  have p := Nat.pow_pos (n:=11*b z.height) (by decide : 0<3)
  refine le_trans ?_ (Nat.pow_le_pow_right (n:=3) (by decide) (by omega : 11*b z.height+1≤12*b z.height))
  rw [pow_succ];omega

end
end Barrier.Lift.Wiring
