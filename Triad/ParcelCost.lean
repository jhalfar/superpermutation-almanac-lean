-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.Parcels

/- Count each return index jointly with its section. -/
namespace Barrier.Lift.Layout
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring
open scoped Classical
set_option synthInstance.maxSize 4096
variable {g s t n i j k h : ℕ} {R : Manifest Display g s t} {K : Arity} {c : Config}
  {d b : Width} {p : Job} {z : Box} {u : Display}
variable {m : Width} {l : Site s t} {r : Patch Display s t} {cost : ℕ → ℕ}

def costAt (m : Width) (i h : ℕ) := (i+1)^4*3^(2*m 1+93+2*m h)

theorem union_bound {α β : Type*} [DecidableEq β] {S : Finset α} {T : α → Finset β}
    (a : ∀ x∈S, (T x).card≤n) : (S.biUnion T).card≤S.card*n :=
  card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ a).trans_eq (smul_eq_mul _ _))

theorem section_fine (K : Arity) (c : Config) (d b : Width) (z : Box) :
    (sections K c d b z).card≤3^(b z.height+5*(z.height/16)+60) := by
  have n := batch_fine b z.height z.child
  apply le_trans (card_filter_le _ _)
  apply le_trans (card_insert_le _ _)
  have e := card_image_le (s:=(marked K c d b z).filter (fun t => t.1=z)) (f:=Prod.snd)
  apply le_trans (Nat.add_le_add_right (e.trans (card_filter_le _ _)) 1)
  unfold marked
  dsimp only
  refine le_trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans n) (card_image_le.trans n))) 1) ?_
  have p := Nat.pow_pos (n:=b z.height+5*(z.height/16)+59) (by decide : 0<3)
  rw [show b z.height+5*(z.height/16)+60=b z.height+5*(z.height/16)+59+1 by omega,pow_succ _ (b z.height+5*(z.height/16)+59)]
  omega

def offered (K : Arity) (c : Config) (d b : Width) (z : Box) :=
  ((range (3^b z.height)).image (fun n => (markBox z n,spare))) ∪ marked K c d b z

def frames (b : Width) (h : ℕ) (a : Branch) :=
  (Icc 1 h ×ˢ range slots ×ˢ range (3^b h)).image (fun p => Box.mk h a p.1 p.2.1 p.2.2 0)

def bundle (K : Arity) (c : Config) (d b : Width) (h : ℕ) (a : Branch) :=
  (frames b h a).biUnion (offered K c d b)

theorem frame_level {a : Branch} (e : z∈frames b h a) : z.height=h := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp e
  rfl

theorem bundle_level {a : Branch} {q : Box × Display} (e : q∈bundle K c d b h a) : q.1.height=h := by
  obtain ⟨z,u,p⟩ := mem_biUnion.mp e
  have t := frame_level u
  rcases mem_union.mp p with r|r
  · obtain ⟨k,_,rfl⟩ := mem_image.mp r
    exact t
  rcases mem_union.mp r with w|w
  · obtain ⟨k,_,rfl⟩ := mem_image.mp w
    exact t
  obtain ⟨k,_,rfl⟩ := mem_image.mp w
  exact t

theorem bundle_mem {a : Branch} (p : z∈localBoxes b h a) (q : u∈sections K c d b z) :
    (z,u)∈bundle K c d b h a := by
  obtain ⟨rfl,rfl,l,r,t,m,n⟩ := local_iff.mp p
  have e : markBox z 0∈frames b z.height z.address := by
    refine mem_image.mpr ⟨(z.level,z.kind,z.child),?_,rfl⟩
    simp only [mem_product,mem_Icc,mem_range]
    exact ⟨⟨l,r⟩,t,m⟩
  refine mem_biUnion.mpr ⟨_,e,?_⟩
  have f : u∈choices K c d b z := (mem_filter.mp q).1
  rcases mem_insert.mp f with j|j
  · rw [j]
    exact mem_union_left _ (mem_image.mpr ⟨z.terminal,mem_range.mpr n,rfl⟩)
  obtain ⟨⟨x,y⟩,p,rfl⟩ := mem_image.mp j
  obtain ⟨g,i⟩ := mem_filter.mp p
  change x=z at i
  subst x
  exact mem_union_right _ g

theorem offered_card (K : Arity) (c : Config) (d b : Width) (z : Box) :
    (offered K c d b z).card≤3^(b z.height+5*(z.height/16)+60) := by
  have n := batch_fine b z.height z.child
  unfold offered marked
  dsimp only
  apply le_trans (card_union_le _ _)
  have f : (range (3^b z.height)).card ≤ 3^(b z.height+5*(z.height/16)+59) := by
    rw [card_range]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine (Nat.add_le_add (card_image_le.trans f) ((card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans n) (card_image_le.trans n)))).trans ?_
  rw [show b z.height+5*(z.height/16)+60=b z.height+5*(z.height/16)+59+1 by omega,pow_succ _ (b z.height+5*(z.height/16)+59)]
  omega

theorem frame_card (b : Width) (h : ℕ) (r : Branch) :
    (frames b h r).card≤3^(b h+h/16+9) := by
  apply le_trans card_image_le
  simp only [card_product,card_range,Nat.card_Icc,Nat.add_sub_cancel]
  have u : h≤3^(h/16+3) := (Nat.le_add_right h 5).trans (level_digits h).le
  have k : slots≤3^6 := by rw [slots];decide
  refine le_trans (Nat.mul_le_mul u (Nat.mul_le_mul_right _ k)) ?_
  simp only [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem bundle_card (K : Arity) (c : Config) (d b : Width) (h : ℕ) (a : Branch) :
    (bundle K c d b h a).card≤3^(2*b h+6*(h/16)+69) := by
  have p (z : Box) (e : z∈frames b h a) :
      (offered K c d b z).card ≤ 3^(b h+5*(h/16)+60) := by
    rw [← frame_level e]
    exact offered_card _ _ _ _ _
  refine (union_bound p).trans ((Nat.mul_le_mul_right _ (frame_card _ _ _)).trans ?_)
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end
end Barrier.Lift.Layout

/- At a fixed address, the top step already records its child there.
A lower step uses a child at its own level and a return one level below.
Charge the two indices together, before forming the product of boxes
and the sections available in them. -/
namespace Barrier.Lift.Layout.Compact
noncomputable section
open Finset Timeline Timeline.Job Marker Ledger Tail Wiring
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {K : Arity} {c : Config} {d b : Width} {X Y : Badge}
  {i j h n : ℕ} {p : Job} {w : Demand} {z : Box} {u : Display} {a : Branch}

def prior (b : Width) (j : ℕ) := if j=0 then 0 else b j

theorem limit (v : Sized K c d b) (l : i≤j) (r : j≤c.H) :
    K i < 3^prior b j := by
  by_cases e : j=0
  · have t : i=0 := by omega
    rw [t,v.tree.zero]
    exact Nat.pow_pos (by decide)
  rw [prior,ite_eq_right e]
  exact v.below l r

def indices (b : Width) (h : ℕ) :=
  range (3^prior b (h-1)) ×ˢ range (3^prior b (h-2))

def compress (p : Job) (h : ℕ) :=
  if p.d=h then (p.r,0) else (p.a,p.r)

def expand (a : Branch) (h j : ℕ) (r : ℕ × ℕ) :=
  if j=h then (a h,r.1) else r

theorem restore (e : (p.box h).address=a) :
    expand a h p.d (compress p h)=(p.a,p.r) := by
  subst a
  unfold expand compress
  by_cases eq : p.d=h
  · simp [eq,Job.box,Job.a]
  simp [eq]

theorem index_mem (v : Sized K c d b) (l : h≤c.H) (r : Proper K c.H p) (e : p.d≤h) :
    compress p h∈indices b h := by
  have f := r.returned
  have j := r.legal.child
  unfold compress indices
  simp only [mem_product,mem_range]
  split
  · exact ⟨f.trans_lt (limit v (by omega) (by omega)), Nat.pow_pos (by decide)⟩
  exact ⟨j.trans (limit v (by omega) (by omega)), f.trans_lt (limit v (by omega) (by omega))⟩

abbrev Payload := (ℕ × ℕ × ℕ) × (ℕ × ℕ) × (Stream × Stream × Trit × Trit) × Demand

def flags (h : ℕ) := Icc 1 h ×ˢ range 4 ×ˢ times

def signs (h : ℕ) :=
  strings (width h) ×ˢ strings (width h) ×ˢ (univ : Finset Trit) ×ˢ (univ : Finset Trit)

def space (b : Width) (h : ℕ) :=
  flags h ×ˢ indices b h ×ˢ signs h ×ˢ demands h

def unpack (K : Arity) (c : Config) (d : Width) (h : ℕ) (a : Branch) (v : Payload) :
    Box × Display :=
  let j := v.1.1
  let op := v.1.2.1
  let idx := expand a h j v.2.1
  let fields := v.2.2.1
  let task : Job := ⟨j,op,idx.2,0,0,fun _ => idx.1⟩
  let z : Box := ⟨h,a,j,op,idx.1,if op=2 then idx.2 else 0⟩
  let s := proposed v.1.2.2 task fields.1 fields.2.1 fields.2.2.1 fields.2.2.2 v.2.2.2
  (z,assign (stock K c) d z s)

def encode (p : Job) (h : ℕ) (X Y : Badge) (w : Demand) : Payload :=
  ((p.d,p.op,X.time),compress p h,(hidden X,hidden Y,X.sign.lamp,Y.sign.lamp),w)

theorem at_step (v : Sized K c d b) (l : h≤c.H)
    (x : Badge.Good (stock K c) X) (y : Badge.Good (stock K c) Y)
    (m : TreeTransfer K c p h X Y w) :
    encode p h X Y w∈space b h := by
  have u : X.place.level≤h := by
    rw [m.pre.1]
    have := m.lo
    change p.fromLevel≤h
    unfold fromLevel;split <;> omega
  have t : Y.place.level≤h := by
    rw [m.post.1]
    have := m.lo
    change p.toLevel≤h
    unfold toLevel;split <;> omega
  have k := m.job.legal.kind
  simp only [encode,space,flags,signs,mem_product,mem_Icc,mem_range,string_mem,mem_univ,and_true]
  exact ⟨⟨⟨m.job.legal.level,m.lo⟩,by omega,mem_times.mpr x.time⟩,
    index_mem v l m.job m.lo,⟨packet_short x v u,packet_short y v t⟩,demand_mem x y u t m.pay⟩

theorem read_back (m : TreeTransfer K c p h X Y w) (e : (p.box h).address=a) :
    unpack K c d h a (encode p h X Y w) =
    (p.box h,assign (stock K c) d (p.box h) (treeCode K p X w)) := by
  unfold unpack encode
  dsimp only
  rw [restore e,← exact_ticket m,←e]
  simp only [ticketOf,packet,proposed,m.pre.2,m.post.2]
  rfl

theorem tree_mem (v : Sized K c d b) (l : h≤c.H) (z0 : z∈localBoxes b h a)
    {s : Ticket} (r : requested (stock K c) d z s u) :
    (z,u)∈(space b h).image (unpack K c d h a) := by
  have f := r.value
  obtain ⟨p,j,X,Y,w,x,y,m,rfl,rfl,_⟩ := r
  have he : j=h := (local_iff.mp z0).1
  subst j
  rw [f]
  exact mem_image.mpr ⟨_,at_step v l x y m,read_back m (local_iff.mp z0).2.1⟩

theorem flags_card (h : ℕ) : (flags h).card≤3^(h/16+8) := by
  have v : h/16 < 3^(h/16) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide : 2≤3) _)
  simp only [flags,times,card_product,card_range,Nat.card_Icc,Nat.add_sub_cancel]
  rw [pow_add]
  omega

theorem signs_card (h : ℕ) : (signs h).card≤3^(2*(h/16)+20) := by
  simp only [signs,card_product,strings_card,card_univ,Trit,Barrier.Digit,ZMod.card]
  rw [←pow_two,←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold width;omega)

theorem space_card (b : Width) (h : ℕ) :
    (space b h).card≤3^(prior b (h-1)+prior b (h-2)+6*(h/16)+61) := by
  rw [space,card_product,card_product,card_product,indices,card_product,card_range,card_range]
  refine (Nat.mul_le_mul (flags_card _)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul (signs_card _) (demands_card _)))).trans ?_
  simp only [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def idle (b : Width) (h : ℕ) (a : Branch) :=
  (localBoxes b h a).image (fun z => (z,spare))

theorem idle_card (b : Width) (h : ℕ) (a : Branch) :
    (idle b h a).card≤3^(2*b h+h/16+9) := by
  unfold idle localBoxes
  apply le_trans card_image_le
  apply le_trans card_image_le
  simp only [card_product,card_range,Nat.card_Icc,Nat.add_sub_cancel]
  have u : h≤3^(h/16+3) := (Nat.le_add_right h 5).trans (level_digits h).le
  have k : slots≤3^6 := by rw [slots];decide
  refine le_trans (Nat.mul_le_mul u (Nat.mul_le_mul_right _ k)) ?_
  simp only [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def endings (K : Arity) (c : Config) (d b : Width) (h : ℕ) :=
  if h=c.H then
    (range slots).biUnion (fun i => (sections K c d b (c.box i)).image (fun u => (c.box i,u)))
  else ∅

theorem endings_card (K : Arity) (c : Config) (d b : Width) (h : ℕ) :
    (endings K c d b h).card≤3^(b h+5*(h/16)+66) := by
  unfold endings
  split
  · rename_i e
    subst h
    let T (i : ℕ) := (sections K c d b (c.box i)).image (fun u => (c.box i,u))
    have w (i : ℕ) (_ : i∈range slots) : (T i).card≤3^(b c.H+5*(c.H/16)+60) :=
      card_image_le.trans (section_fine K c d b (c.box i))
    have k : (range slots).card ≤ 3^6 := by rw [card_range,slots];decide
    refine (union_bound w).trans ((Nat.mul_le_mul_right _ k).trans ?_)
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  simp

def active (K : Arity) (c : Config) (d b : Width) (h : ℕ) (a : Branch) :=
  (bundle K c d b h a).filter (fun y => y.1∈localBoxes b h a ∧ y.2∈sections K c d b y.1)

theorem active_mem (l : z∈localBoxes b h a) (q : u∈sections K c d b z) :
    (z,u)∈active K c d b h a :=
  mem_filter.mpr ⟨bundle_mem l q,l,q⟩

theorem active_cover (v : Sized K c d b) (l : h≤c.H) :
    active K c d b h a ⊆ idle b h a ∪ (space b h).image (unpack K c d h a) ∪ endings K c d b h := by
  rintro ⟨z,u⟩ m
  have g : z∈localBoxes b h a ∧ u∈sections K c d b z := (mem_filter.mp m).2
  obtain ⟨t,q⟩ := g
  rcases (section_iff v).mp q with rfl|⟨_,r⟩|⟨i,_,rfl,_⟩
  · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨z,t,rfl⟩))
  · exact mem_union_left _ (mem_union_right _ (tree_mem v l t r))
  have he : c.H=h := (local_iff.mp t).1
  have ic : 4+i<slots := (local_iff.mp t).2.2.2.2.1
  refine mem_union_right _ ?_
  rw [endings,ite_eq_left he.symm]
  exact mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),mem_image.mpr ⟨u,q,rfl⟩⟩

def rebate (h : ℕ) := if h≤2 then 35 else if h=3 then 10 else 9

def volume (h n : ℕ) := 2*n+6*(h/16)+69-rebate h

def Charged (b : Width) (h : ℕ) : Prop :=
  prior b (h-1)+prior b (h-2)+rebate h ≤ 2*b h+7

theorem active_card (v : Sized K c d b) (p : 1≤h) (q : h≤c.H) (e : Charged b h) :
    (active K c d b h a).card≤3^volume h (b h) := by
  have t := v.lower h q
  have r : rebate h≤35 := by unfold rebate;split_ifs <;> decide
  unfold Charged at e
  let m := volume h (b h) - 1
  have small : 2*b h+h/16+9≤m := by unfold m volume;omega
  have core : prior b (h-1)+prior b (h-2)+6*(h/16)+61≤m := by unfold m volume;omega
  have last : b h+5*(h/16)+66≤m := by unfold m volume;omega
  have upper : m+1=volume h (b h) := by unfold m volume;omega
  have i := (idle_card b h a).trans (Nat.pow_le_pow_right (by decide) small)
  have f := (space_card b h).trans (Nat.pow_le_pow_right (by decide) core)
  have g := (endings_card K c d b h).trans (Nat.pow_le_pow_right (by decide) last)
  refine (card_le_card (active_cover v q)).trans ((card_union_le _ _).trans ?_)
  refine (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add i (card_image_le.trans f))) g).trans ?_
  rw [←upper,pow_succ]
  omega

-- When the index has at most 129 trits, sixteen tests per trit fit in seven.
def trialWidth (n : ℕ) := if 42≤n ∧ n≤129 then 7 else n/6

theorem trial_le (n : ℕ) : trialWidth n ≤ n/6 := by
  unfold trialWidth
  split <;> omega
end
end Barrier.Lift.Layout.Compact

namespace Barrier.Lift.Layout
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring
open scoped Classical
set_option synthInstance.maxSize 4096
variable {g s t n i j k h : ℕ} {R : Manifest Display g s t} {K : Arity} {c : Config}
  {d b : Width} {p : Job} {z : Box} {u : Display}
variable {m : Width} {l : Site s t} {r : Patch Display s t} {cost : ℕ → ℕ}

def groupedPairs (K : Arity) (c : Config) (d b : Width) (h : ℕ) :=
  (edges K c.H h).biUnion (Compact.active K c d b h)

def laySites (m : Width) (s t : ℕ) (p : Box × Display) :=
  (bandSites m s t p.1).image (fun i => (p.1,p.2,i))

theorem grouped_card (sz : Sized K c d b) (lo : 1≤h) (hi : h≤c.H)
    (e : Compact.Charged b h) :
    (groupedPairs K c d b h).card≤(edges K c.H h).card*3^Compact.volume h (b h) :=
  union_bound (fun _ _ => Compact.active_card sz lo hi e)

theorem at_height_le (sz : Sized K c d b) (lo : 1≤h) (hi : h≤c.H)
    (cd : Compact.Charged b h) :
    (atHeight K c d b m s t h).card ≤
    (edges K c.H h).card*3^Compact.volume h (b h)*(m h*t) := by
  let R := groupedPairs K c d b h
  have v : atHeight K c d b m s t h ⊆ R.biUnion (laySites m s t) := by
    intro w e
    obtain ⟨l,y,q⟩ := atHeight_iff.mp e
    obtain ⟨p,z⟩ := layer_iff.mp l
    have g : (w.1,w.2.1)∈R := mem_biUnion.mpr ⟨_,p,Compact.active_mem z y⟩
    exact mem_biUnion.mpr ⟨_,g,mem_image.mpr ⟨w.2.2,in_band.mpr q,rfl⟩⟩
  have u (z : Box × Display) (e : z∈R) : (laySites m s t z).card≤m h*t := by
    obtain ⟨_,_,p⟩ := mem_biUnion.mp e
    rw [← bundle_level (mem_filter.mp p).1]
    exact card_image_le.trans (band_card _ _ _ _)
  exact (card_le_card v).trans ((union_bound u).trans (Nat.mul_le_mul_right _ (grouped_card sz lo hi cd)))

-- Read the allowance from the register. A padded field can be wider
-- than the digits it contains, so charge the digits directly.
def allowance (r : ℕ) := r+433-min 22 (r-80)

-- Reserve half the budget for the first twelve heights and restart
-- the geometric charges at height thirteen.
def refund (h : ℕ) := if 13 ≤ h then 12 else 0

def budgetAt (d _b : Width) (h : ℕ) :=
  allowance (d 0)+(∑ i∈Icc 1 (h-1), d i)-h+refund h

def Fits (d b m : Width) (h : ℕ) : Prop :=
  m h ≤ 3^Compact.trialWidth (b h) ∧
  Compact.volume h (b h)+Compact.trialWidth (b h)+2*m h+3*m 1+353 ≤ budgetAt d b h ∧
  Compact.Charged b h

theorem layer_reorder (x y z p q : ℕ) :
    x*y*z*(p*q) = p*(x*(y*z*q)) := by ac_rfl

theorem height_cost (sz : Sized K c d b) (lo : 1≤h) (hi : h≤c.H)
    (u : Fits d b m h) (v : t≤3^(m 1+260)) :
    (atHeight K c d b m s t h).card*costAt m i h≤
      (i+1)^4*((edges K c.H h).card*3^(budgetAt d b h)) := by
  have r := (at_height_le (K:=K) (c:=c) (d:=d) (b:=b) (m:=m) (s:=s) (t:=t) (h:=h) sz lo hi u.2.2).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul u.1 v))
  refine le_trans (Nat.mul_le_mul_right (costAt m i h) r) ?_
  have w := u.2.1
  rw [costAt,layer_reorder]
  simp only [←pow_add]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))

theorem total_cost (sz : Sized K c d b) (u : ∀ h, 1 ≤ h → h ≤ c.H → Fits d b m h) (v : t≤3^(m 1+260)) :
    ∑ r∈parcels K c d b m s t, costAt m i r.1.height≤
      (i+1)^4*(∑ h∈Icc 1 c.H, (edges K c.H h).card*3^(budgetAt d b h)) := by
  rw [by_height,mul_sum]
  apply sum_le_sum
  intro h e
  obtain ⟨l,q⟩ := mem_Icc.mp e
  exact height_cost sz l q (u _ l q) v
end
end Barrier.Lift.Layout
