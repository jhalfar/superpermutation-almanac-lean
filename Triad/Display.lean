-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.Overlay
import Triad.Hue
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod

/-! A physical word. The header, parked phases, lights, clock
and file use separate coordinates. The last coordinate overlays
temporary data and the lower address. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096
variable {K : Arity} {c : Config} {A : Stock K c} {X Y V W : Badge}
  {i j k h r n m : ℕ} {p q : Job} {w v : Demand} {z : Box}

abbrev Header := Marker.Label → Digit
abbrev Display := (Header × Latent) × (Lights × Trit) × (Fields × File) × Fields

def shown (X : Badge) := showAt X.face (signCode X.face.phase (X.B X.face.phase) X.sign)
def records (X : Badge) := X.log.page.logs X.time
def stubs (X : Badge) := X.log.page.receipts X.time
-- Adjacent cuts use disjoint sets of nonzero payloads. Keep both
-- parity lanes for the light and parked stream.
def quiet (k : ℕ) := k=0 ∨ (3≤k ∧ (k<6 ∨ k%2=1))

def balanced (V W : Badge) :=
  (quiet V.place.kind ∨ quiet W.place.kind) ∧
  (V.place.kind=0 → V.place.level≤W.place.level) ∧
  (W.place.kind=0 → W.place.level≤V.place.level)

def depthValue (X : Badge) := if X.place.kind=0 then 0 else X.sign.count

def beaconBit (X : Badge) : Stream := fun i =>
  if i=0 then X.sign.lamp else X.B X.face.phase (i-1)

def beacon (X : Badge) := showAt X.face (beaconBit X)

def bend (x : Stream) : Stream := fun i =>
  x (2*i)*x (2*i)+x (2*i+1)*x (2*i+1)

def curve (x : ℕ) := bend (trits x)

set_option maxHeartbeats 800000 in
theorem curve_cell : ∀ a b c d u v : Digit, -a-c= -u-u → -b-d= -v-v →
    -(a*a+b*b)-(c*c+d*d)= -(u*u+v*v)-(u*u+v*v) →
    a=u ∧ b=v ∧ c=u ∧ d=v := by decide

theorem bend_read {x y z : Stream} (a : -x-y= -z-z)
    (b : -bend x-bend y= -bend z-bend z) : x=z ∧ y=z := by
  have g (i : ℕ) := curve_cell _ _ _ _ _ _ (congrFun a (2*i)) (congrFun a (2*i+1)) (congrFun b i)
  constructor
  · funext j
    rcases (show j=2*(j/2) ∨ j=2*(j/2)+1 by omega) with p|p
    · exact p.symm ▸ (g (j/2)).1
    exact p.symm ▸ (g (j/2)).2.1
  funext j
  rcases (show j=2*(j/2) ∨ j=2*(j/2)+1 by omega) with p|p
  · exact p.symm ▸ (g (j/2)).2.2.1
  exact p.symm ▸ (g (j/2)).2.2.2

theorem curve_read {x y z : ℕ} (a : -trits x-trits y= -trits z-trits z)
    (b : -curve x-curve y= -curve z-curve z) : x=z ∧ y=z :=
  ⟨trits_inj (bend_read a b).1,trits_inj (bend_read a b).2⟩

def transit (V W : Badge) :=
  (V.place.kind=2 → W.place.kind=0 ∧ V.place.level=W.place.level ∧ 0<V.place.level) ∧
  (W.place.kind=2 → V.place.kind=0 ∧ W.place.level=V.place.level+1 ∧ W.sign.terminal=V.sign.count)

def signalCurve (X : Badge) : Stream :=
  if X.place.kind=0 then curve X.sign.count else
  if X.place.kind=2 then -curve X.sign.terminal else trits X.sign.terminal

def pulse (X : Badge) : Fields := fun i j =>
  if 2 ≤ i then 0 else
    if j%4=3 then beacon X i (j/4) else
    if j%4=2 then signalCurve X (2*(j/4)+i) else
    trits (depthValue X) (4*(j/4)+2*i+j%4)

theorem pulse_trimmed (X : Badge) : trimmed 2 (pulse X) := by
  intro i l
  funext j
  exact ite_eq_left l

theorem pulse_long (X : Badge) (j : ℕ) :
    pulse X (j%4/2) (4*(j/4)+j%2)=trits (depthValue X) j := by
  set k := 4*(j/4)+j%2
  rw [pulse,ite_eq_right (show ¬2≤j%4/2 by omega),ite_eq_right (show k%4≠3 by omega),
    ite_eq_right (show k%4≠2 by omega),show 4*(k/4)+2*(j%4/2)+k%4=j by omega]

theorem pulse_curve (X : Badge) (j : ℕ) :
    pulse X (j%2) (4*(j/2)+2)=signalCurve X j := by
  set k := 4*(j/2)+2
  rw [pulse,ite_eq_right (show ¬2≤j%2 by omega),ite_eq_right (show k%4≠3 by omega),
    ite_eq_left (show k%4=2 by omega),show 2*(k/4)+j%2=j by omega]

theorem pulse_old (X : Badge) (i j : ℕ) :
    pulse X i (4*j+3)=beacon X i j := by
  by_cases h : 2 ≤ i
  · have e : i≠X.face.parity := by unfold Face.parity;omega
    rw [pulse,ite_eq_left h,beacon,showAt,ite_eq_right e]
    rfl
  rw [pulse,ite_eq_right h,ite_eq_left (show (4*j+3)%4=3 by omega),
    show (4*j+3)/4=j by omega]

def shadow (X : Badge) : Fields := fun i =>
  if X.place.kind=2 ∧ X.place.level=i+1 then trits X.sign.terminal else 0

-- Place a receipt in the same lane as the record that is being retired.
-- On a legal step that lane contains the negative of two equal streams.
-- A check digit per pair of trits forces equality on the other step as well.
def pageCheck (x : Copies) : Stream :=
  bend (code x.recent) + bend (code x.due) - bend (code x.receipt)

def joined (x : Copies) (t : ℕ) : Fields := x.logs t - x.receipts t

section
variable {x y a b : Copies} {u : Write} {t : ℕ}

theorem pageCheck_delta (s : Ledger.Shift a b u) :
    pageCheck b-pageCheck a=bend (code u.fresh)-bend (code u.retire)-bend (code u.retire)+bend (code u.erase) := by
  rw [pageCheck,pageCheck,← s.new,← s.same,← s.carried,← s.retired,← s.erased]
  abel

theorem joined_same (p : joined x t=joined y t) :
    x.logs t=y.logs t ∧ x.receipts t=y.receipts t := by
  have e := congrFun p ((t+1)%4)
  simp only [joined,Pi.sub_apply,Copies.logs,Copies.receipts,
    ite_eq_right (by omega : (t+1)%4≠(t+3)%4),
    ite_eq_right (by omega : (t+1)%4≠(t+2)%4),ite_true,zero_sub,neg_inj] at e
  have f : x.receipts t=y.receipts t := by funext i; rw [Copies.receipts,Copies.receipts,e]
  unfold joined at p
  rw [f] at p
  exact ⟨sub_left_inj.mp p,f⟩

theorem joined_shift (s : Ledger.Shift a b u)
    (p : joined y (t+1)-joined x t=joined b (t+1)-joined a t)
    (q : pageCheck y-pageCheck x=pageCheck b-pageCheck a) : Ledger.Shift x y u := by
  have f := congrFun p (t%4)
  have l := congrFun p ((t+3)%4)
  have d := congrFun p ((t+2)%4)
  have e := congrFun p ((t+1)%4)
  have h : t%4 ≠ (t+3)%4 := by omega
  have m : t%4 ≠ (t+2)%4 := by omega
  have n : (t+2)%4 ≠ (t+3)%4 := by omega
  have o : (t+2)%4 ≠ (t+1)%4 := by omega
  have r : t%4 ≠ (t+1)%4 := by omega
  have v : (t+3)%4 ≠ (t+1)%4 := by omega
  simp only [joined,Pi.sub_apply,Copies.logs,Copies.receipts,
    show (t+1+3)%4=t%4 by omega,show (t+1+2)%4=(t+3)%4 by omega,
    show (t+1+1)%4=(t+2)%4 by omega,
    ite_eq_right h,ite_eq_right m,ite_eq_right n,ite_eq_right o,ite_eq_right r,ite_eq_right v,
    ite_eq_right h.symm,ite_eq_right m.symm,ite_eq_right n.symm,ite_eq_right o.symm,
    ite_eq_right r.symm,ite_eq_right v.symm,
    ite_true,sub_zero,zero_sub,neg_neg,← s.new,← s.same,← s.retired,← s.carried,
    ← s.erased,sub_self,sub_eq_zero] at f l d e
  have chk : -bend (code y.receipt)-bend (code x.due)=
      -bend (code u.retire)-bend (code u.retire) := by
    rw [pageCheck_delta s,pageCheck,pageCheck,f,l,e] at q
    apply add_left_cancel (a := bend (code u.fresh)+bend (code u.erase))
    calc
      _ = bend (code u.fresh) + bend (code x.recent) - bend (code y.receipt) -
        (bend (code x.recent) + bend (code x.due) - bend (code u.erase)) := by abel
      _ = _ := q.trans (by abel)
  obtain ⟨k,g⟩ := bend_read d chk
  exact ⟨code_injective f.symm,code_injective l.symm,code_injective g.symm,
    code_injective k.symm,code_injective e.symm⟩

theorem paired_delta (s : Ledger.Shift a b u) (z : Ledger.Shift x y u) (t : ℕ) :
    y.logs (t+1)-x.logs t=b.logs (t+1)-a.logs t ∧
    y.receipts (t+1)-x.receipts t=b.receipts (t+1)-a.receipts t := by
  have h := s.added t
  have g := z.added t
  constructor <;> funext i
  · rw [Pi.sub_apply,Pi.sub_apply,h.logs,g.logs,add_sub_cancel_left,add_sub_cancel_left]
  rw [Pi.sub_apply,Pi.sub_apply,h.receipts,g.receipts,add_sub_cancel_left,add_sub_cancel_left]

end

-- Use the three direct lanes and the two sums in the existing braid.
def headLanes (p : Fields) : Fields := fun i => if i<3 then p i else 0
def pairedLanes (p : Fields) (q : Stream) : Fields := fun i =>
  if i=0 then p 3 else if i=3 then q else 0

def foldPacket (x p : Fields) (q : Stream) := weave x (headLanes p) (pairedLanes p q)

theorem lanes_visible (p : Fields) (q : Stream) : visible 2 (headLanes p) (pairedLanes p q) := by
  refine ⟨fun i a => ite_eq_right (by omega),?_,ite_eq_right (by decide),?_⟩
  · intro i a
    rw [pairedLanes,ite_eq_right (by omega : i≠0),ite_eq_right (by omega : i≠3)]
  intro i a b
  rw [pairedLanes,ite_eq_right b,ite_eq_right a]

theorem packet_sub (x p : Fields) (q : Stream) (y r : Fields) (s : Stream) :
    foldPacket x p q-foldPacket y r s=foldPacket (x-y) (p-r) (q-s) := by
  rw [foldPacket,foldPacket,foldPacket,weave_sub]
  congr 1
  · funext i
    simp only [headLanes,Pi.sub_apply]
    split <;> simp
  funext i
  simp only [pairedLanes,Pi.sub_apply]
  split_ifs <;> simp

theorem unpacket {x p y r : Fields} {q s : Stream}
    (a : trimmed 2 x) (b : trimmed 4 p) (c : trimmed 2 y) (d : trimmed 4 r)
    (e : foldPacket x p q=foldPacket y r s) : x=y ∧ p=r ∧ q=s := by
  obtain ⟨u,v,w⟩ := unweave a (lanes_visible p q) c (lanes_visible r s) e
  refine ⟨u,?_,?_⟩
  · funext i
    by_cases h : i<3
    · simpa only [headLanes,ite_eq_left h] using congrFun v i
    by_cases l : i=3
    · subst i
      simpa only [pairedLanes,ite_true] using congrFun w 0
    rw [b _ (by omega),d _ (by omega)]
  simpa only [pairedLanes,ite_true,ite_eq_right (by decide : (3:ℕ)≠0)] using congrFun w 3

def merged (X : Badge) := records X - stubs X

def temporary (X : Badge) := foldPacket (pulse X) (merged X) (pageCheck X.log.page)
def address (X : Badge) : Fields := fun i => trits (placeAt X.place i)

def physical (X : Badge) := address X - shadow X

def printAt (c : Config) (d : Width) (X : Badge) : Display :=
  ((Marker.compact X.face.label,park X.face X.B),(X.light,X.path c.H),
    (counter c X.clock,X.log.R),combine d (physical X) (temporary X))

variable {d : Width}

def Difference (c : Config) (d : Width) (X Y V W : Badge) :=
  printAt c d Y-printAt c d X=printAt c d W-printAt c d V

structure Main (c : Config) (X Y V W : Badge) : Prop where
  label : Marker.compact Y.face.label-Marker.compact X.face.label=Marker.compact W.face.label-Marker.compact V.face.label
  latent : park Y.face Y.B-park X.face X.B=park W.face W.B-park V.face V.B
  lamps : Y.light-X.light=W.light-V.light
  path : Y.path c.H-X.path c.H=W.path c.H-V.path c.H
  clock : counter c Y.clock-counter c X.clock=counter c W.clock-counter c V.clock
  file : Y.log.R-X.log.R=W.log.R-V.log.R

structure SameStep (c : Config) (X Y V W : Badge) : Prop extends Main c X Y V W where
  index : address Y-address X=address W-address V
  shifted : physical Y-physical X=physical W-physical V
  mark : shown Y-shown X=shown W-shown V
  pulses : pulse Y-pulse X=pulse W-pulse V
  logs : records Y-records X=records W-records V
  receipts : stubs Y-stubs X=stubs W-stubs V
  checks : pageCheck Y.log.page-pageCheck X.log.page=pageCheck W.log.page-pageCheck V.log.page

theorem Difference.iff :
    Difference c d X Y V W ↔ Main c X Y V W ∧
    combine d (physical Y-physical X) (temporary Y-temporary X)=
      combine d (physical W-physical V) (temporary W-temporary V) := by
  unfold Difference printAt
  simp only [Prod.mk_sub_mk,Prod.mk.injEq,combine_sub]
  constructor
  · rintro ⟨⟨l,p⟩,⟨r,a⟩,⟨s,t⟩,q⟩
    exact ⟨⟨l,p,r,a,s,t⟩,q⟩
  rintro ⟨⟨l,p,r,a,s,t⟩,q⟩
  exact ⟨⟨l,p⟩,⟨r,a⟩,⟨s,t⟩,q⟩

theorem Difference.main (e : Difference c d X Y V W) : Main c X Y V W :=
  (Difference.iff.mp e).1

theorem SameStep.difference (e : SameStep c X Y V W) : Difference c d X Y V W := by
  refine Difference.iff.mpr ⟨e.toMain,?_⟩
  rw [e.shifted,temporary,temporary,temporary,temporary,packet_sub,packet_sub,
    e.pulses,e.checks,merged,merged,merged,merged,sub_sub_sub_comm (records Y),
    sub_sub_sub_comm (records W),e.logs,e.receipts]

def spare : Display := ((Marker.blank,0),(0,0),(0,0),0)

theorem impossible (c : Config) (d : Width) (X Y : Badge) : printAt c d Y-printAt c d X≠spare := by
  intro h
  have l : Marker.compact Y.face.label-Marker.compact X.face.label=Marker.blank :=
    congrArg (fun a : Display => a.1.1) h
  exact blank_ne _ _ (Nat.mod_lt _ (by decide)) l

end
end Barrier.Lift.Wiring
