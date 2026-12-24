-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.Display

/-! Disjointness after the phase levels have been recognized. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096
variable {K : Arity} {c : Config} {A : Stock K c} {X Y V W : Badge}
  {i j k h r n m : ℕ} {p q : Job} {w v : Demand} {z : Box}

variable {d : Width}

def near (i j : ℕ) := i≤j+1 ∧ j≤ i+1
def fitsAt (i j : ℕ) := 1≤j ∧ i≤j+1 ∧ j≤max 1 i

def Sufficient (A : Stock K c) (d : Width) := ∀ X, Badge.Good A X → ∀ j, fitsAt X.place.level j →
  (X.place.kind=2 → j≤max 1 (X.place.level-1)) → SplitAt d j (physical X) (temporary X)

theorem quiet_values (a : Badge.Good A X) (k : quiet X.place.kind) :
    depthValue X=0 ∧ X.sign.terminal=0 := by
  unfold depthValue
  rcases a.place with ⟨p,h,o,t⟩|⟨j,h,o,t⟩
  · rw [o] at k ⊢
    rw [t]
    change quiet p.fromKind at k
    change (if p.fromKind=0 then 0 else p.fromCount)=0 ∧ oldR p=0
    have q : p.fromKind=0 := by
      have g : p.fromKind≤2 := by unfold fromKind;split_ifs <;> omega
      unfold quiet at k
      omega
    rw [ite_eq_left q]
    have r : p.op≠3 := by intro e;simp [fromKind,e] at q
    simp [oldR,r]
  rw [o] at k ⊢
  rw [t]
  change quiet (kind c.k j) at k
  change (if kind c.k j=0 then 0 else (c.mark j X.clock (c.signal X.light)).count)=0 ∧
    (c.mark j X.clock (c.signal X.light)).terminal=0
  have e : ¬commit j := by
    intro g
    unfold commit at g
    have d : ¬(j=0 ∨ j=length c.k) := by unfold length;omega
    rw [kind,ite_eq_right d] at k
    unfold quiet at k
    omega
  rw [Config.mark,signature,ite_eq_right e]
  unfold kind
  split_ifs <;> first | exact ⟨rfl,rfl⟩ | omega

theorem place_values (a : Badge.Good A X) :
    X.place.count=(if X.place.kind≤2 then X.sign.count else 0) := by
  rcases a.place with ⟨p,h,o,t⟩|⟨j,h,o,t⟩
  · rw [o,t]
    change p.fromCount=(if p.fromKind≤2 then p.fromCount else 0)
    rw [ite_eq_left (show p.fromKind≤2 by unfold fromKind;split_ifs <;> omega)]
  rw [o,t]
  change (if j=0 then c.K else 0)=(if kind c.k j≤2 then (c.mark j X.clock (c.signal X.light)).count else 0)
  have f : j=0 ∨ j=length c.k → ¬commit j := by unfold commit length;omega
  by_cases e : j=0 ∨ j=length c.k
  · rw [kind,ite_eq_left e,Config.mark,signature,ite_eq_right (f e),ite_eq_left (show 0≤2 by decide)]
  rw [kind,ite_eq_right e,ite_eq_right (show ¬j+2≤2 by omega),ite_eq_right (show j≠0 by omega)]

theorem no_lower (a : Badge.Good A X) (l : i≤X.place.level) : X.place.path i=0 := by
  rcases a.place with ⟨p,_,h,_⟩|⟨j,_,h,_⟩
  · rw [h] at l ⊢
    exact ite_eq_right (not_lt.mpr l)
  rw [h];rfl

theorem pulse_beam (e : pulse Y-pulse X=pulse W-pulse V) :
    beacon Y-beacon X=beacon W-beacon V := by
  funext i j
  simpa only [Pi.sub_apply,pulse_old] using congrFun (congrFun e i) (4*j+3)

theorem pulse_value (e : pulse Y-pulse X=pulse W-pulse V) :
    trits (depthValue Y)-trits (depthValue X)=trits (depthValue W)-trits (depthValue V) := by
  funext j
  simpa only [Pi.sub_apply,pulse_long] using congrFun (congrFun e (j%4/2)) (4*(j/4)+j%2)

theorem pulse_signal (e : pulse Y-pulse X=pulse W-pulse V) :
    signalCurve Y-signalCurve X=signalCurve W-signalCurve V := by
  funext j
  simpa only [Pi.sub_apply,pulse_curve] using congrFun (congrFun e (j%2)) (4*(j/2)+2)

theorem same_digits (a : Badge.Good A X) (b : Badge.Good A Y) (r : Badge.Good A V) (s : Badge.Good A W)
    (f : X.face=V.face) (g : Y.face=W.face) (t : balanced V W)
    (e : pulse Y-pulse X=pulse W-pulse V) :
    depthValue X=depthValue V ∧ depthValue Y=depthValue W := by
  have p := pulse_value e
  have k : X.place.kind=V.place.kind := congrArg Face.kind f
  have l : Y.place.kind=W.place.kind := congrArg Face.kind g
  rcases t.1 with h|h
  · rw [(quiet_values a (k ▸ h)).1,(quiet_values r h).1] at p ⊢
    exact ⟨rfl,trits_inj (sub_left_inj.mp p)⟩
  rw [(quiet_values b (l ▸ h)).1,(quiet_values s h).1] at p ⊢
  exact ⟨trits_inj (sub_right_inj.mp p),rfl⟩

theorem shadow_free (e : V.place.kind≠2) : shadow V=0 := by
  funext i
  exact ite_eq_right (fun h => e h.1)

theorem shadow_copy (f : X.face=V.face) (q : X.sign.terminal=V.sign.terminal) :
    shadow X=shadow V := by
  have k : X.place.kind=V.place.kind := congrArg Face.kind f
  have l : X.place.level=V.place.level := congrArg Face.level f
  funext i
  rw [shadow,shadow,k,l,q]

theorem lower_slot (a : Badge.Good A X) (h : i+1=X.place.level) :
    address X i=0 := by
  rw [address,placeAt,ite_eq_right (by omega : i≠X.place.level),no_lower a (by omega),trits_zero]

theorem term_slot (a : Badge.Good A X) (k : X.place.kind=2) (h : i+1=X.place.level) :
    physical X i= -trits X.sign.terminal := by
  rw [physical,Pi.sub_apply,lower_slot a h,shadow,ite_eq_left ⟨k,h.symm⟩,zero_sub]

theorem zero_slot (a : Badge.Good A X) (k : X.place.kind=0) (h : i=X.place.level) :
    physical X i=trits X.sign.count := by
  rw [physical,shadow_free (by omega : X.place.kind≠2),sub_zero,address,placeAt,ite_eq_left h,
    place_values a,ite_eq_left (show X.place.kind≤2 by omega)]

theorem return_read (a : Badge.Good A X) (b : Badge.Good A Y) (r : Badge.Good A V) (s : Badge.Good A W)
    (f : X.face=V.face) (g : Y.face=W.face) (tr : transit V W)
    (e : physical Y-physical X=physical W-physical V) (p : pulse Y-pulse X=pulse W-pulse V)
    (k : W.place.kind=2) : Y.sign.terminal=W.sign.terminal := by
  obtain ⟨l,d,c⟩ := tr.2 k
  have x : X.place.kind=0 := (congrArg Face.kind f).trans l
  have y : Y.place.kind=2 := (congrArg Face.kind g).trans k
  have i : X.place.level=V.place.level := congrArg Face.level f
  have j : Y.place.level=W.place.level := congrArg Face.level g
  have u := congrFun e V.place.level
  rw [Pi.sub_apply,Pi.sub_apply,term_slot b y (by omega),term_slot s k d.symm,
    zero_slot a x i.symm,zero_slot r l rfl,c] at u
  have t := pulse_signal p
  simp only [signalCurve,x,y,k,l,ite_true,ite_false,show ¬(2:ℕ)=0 by decide,c] at t
  exact (curve_read u t).1.trans c.symm

theorem plain_lower (a : Badge.Good A X) (l : X.place.kind=0) (h : i+1=X.place.level) :
    physical X i=0 := by
  rw [physical,shadow_free (by omega : X.place.kind≠2),sub_zero,lower_slot a h]

theorem depart_read (a : Badge.Good A X) (b : Badge.Good A Y) (r : Badge.Good A V) (s : Badge.Good A W)
    (f : X.face=V.face) (g : Y.face=W.face) (tr : transit V W)
    (e : physical Y-physical X=physical W-physical V) (k : V.place.kind=2) :
    X.sign.terminal=V.sign.terminal := by
  obtain ⟨l,d,c⟩ := tr.1 k
  have x : X.place.kind=2 := (congrArg Face.kind f).trans k
  have y : Y.place.kind=0 := (congrArg Face.kind g).trans l
  have i : X.place.level=V.place.level := congrArg Face.level f
  have j : Y.place.level=W.place.level := congrArg Face.level g
  set u := V.place.level-1
  have w := congrFun e u
  rw [Pi.sub_apply,Pi.sub_apply,term_slot a x (by omega),term_slot r k (by omega),
    plain_lower b y (by omega),plain_lower s l (by omega)] at w
  exact trits_inj (neg_inj.mp (sub_right_inj.mp w))

theorem same_shadow (f : X.face=V.face) (q : V.place.kind=2 → X.sign.terminal=V.sign.terminal) :
    shadow X=shadow V := by
  by_cases k : V.place.kind=2
  · exact shadow_copy f (q k)
  have x : X.place.kind=V.place.kind := congrArg Face.kind f
  rw [shadow_free k,shadow_free (by omega : X.place.kind≠2)]

theorem move_read (f : X.face=V.face) (g : Y.face=W.face)
    (e : physical Y-physical X=physical W-physical V)
    (q : V.place.kind=2 → X.sign.terminal=V.sign.terminal)
    (v : W.place.kind=2 → Y.sign.terminal=W.sign.terminal) :
    address Y-address X=address W-address V := by
  unfold physical at e
  rw [same_shadow f q,same_shadow g v,sub_sub_sub_comm,sub_sub_sub_comm (address W)] at e
  exact sub_left_inj.mp e

theorem count_visible (a : Badge.Good A X) (r : Badge.Good A V) (f : X.face=V.face)
    (k : V.place.kind≠0) (v : depthValue X=depthValue V) :
    X.place.count=V.place.count := by
  have g : X.place.kind=V.place.kind := congrArg Face.kind f
  simp only [depthValue,g,ite_eq_right k] at v
  rw [place_values a,place_values r,g,v]

theorem same_count (a : Badge.Good A X) (b : Badge.Good A Y) (r : Badge.Good A V) (s : Badge.Good A W)
    (f : X.face=V.face) (g : Y.face=W.face) (k : V.place.kind≠W.place.kind)
    (l : V.place.kind=0 → V.place.level≤W.place.level)
    (v : depthValue X=depthValue V) (w : depthValue Y=depthValue W)
    (e : address Y-address X=address W-address V) : X.sign.count=V.sign.count := by
  have h : X.place.kind=V.place.kind := congrArg Face.kind f
  by_cases t : V.place.kind=0
  swap
  · simpa only [depthValue,h,ite_eq_right t] using v
  have i : X.place.level=V.place.level := congrArg Face.level f
  have j : Y.place.level=W.place.level := congrArg Face.level g
  have y := count_visible b s g (show W.place.kind≠0 by omega) w
  have m := l t
  have same : address Y V.place.level=address W V.place.level := by
    rw [address,address,placeAt,placeAt,no_lower b (j ▸ m),no_lower s m,y,j]
  have z := congrFun e V.place.level
  simp only [Pi.sub_apply,same,sub_right_inj] at z
  have q : placeAt X.place V.place.level=placeAt V.place V.place.level := trits_inj z
  simpa only [placeAt,i,ite_true,place_values a,place_values r,h,t,
    ite_eq_left (show 0≤2 by decide)] using q

theorem read_beacon (f : X.face=V.face) (k : X.sign.count=V.sign.count)
    (t : X.sign.terminal=V.sign.terminal) (e : beaconBit X=beaconBit V) : shown X=shown V := by
  have p : X.sign.lamp=V.sign.lamp := by simpa [beaconBit] using congrFun e 0
  have l : X.B X.face.phase=V.B V.face.phase := by
    funext j
    simpa [beaconBit] using congrFun e (j+1)
  have s : X.sign=V.sign := by
    exact (show ∀ x y : Signature, x.count=y.count → x.terminal=y.terminal → x.lamp=y.lamp → x=y
      from by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl rfl rfl;rfl) _ _ k t p
  rw [shown,shown,l,s,f]

theorem quiet_signal (a : Badge.Good A X) (r : Badge.Good A V) (f : X.face=V.face)
    (k : quiet V.place.kind) (e : X.sign.count=V.sign.count) :
    signalCurve X=signalCurve V := by
  have x : X.place.kind=V.place.kind := congrArg Face.kind f
  rw [signalCurve,signalCurve,x,e,(quiet_values r k).2,(quiet_values a (x ▸ k)).2]

theorem signal_inj (a : Badge.Good A X) (r : Badge.Good A V) (f : X.face=V.face)
    (q : V.place.kind=2 → X.sign.terminal=V.sign.terminal) (e : signalCurve X=signalCurve V) :
    X.sign.terminal=V.sign.terminal := by
  have x : X.place.kind=V.place.kind := congrArg Face.kind f
  by_cases k : V.place.kind=2
  · exact q k
  by_cases u : V.place.kind=0
  · have l : quiet V.place.kind := Or.inl u
    exact (quiet_values a (x ▸ l)).2.trans (quiet_values r l).2.symm
  rw [signalCurve,signalCurve,x,ite_eq_right u,ite_eq_right u,ite_eq_right k,ite_eq_right k] at e
  exact trits_inj e

theorem signal_pair (a : Badge.Good A X) (b : Badge.Good A Y) (r : Badge.Good A V) (s : Badge.Good A W)
    (f : X.face=V.face) (g : Y.face=W.face) (t : balanced V W)
    (x : X.sign.count=V.sign.count) (y : Y.sign.count=W.sign.count)
    (q : V.place.kind=2 → X.sign.terminal=V.sign.terminal)
    (v : W.place.kind=2 → Y.sign.terminal=W.sign.terminal)
    (p : pulse Y-pulse X=pulse W-pulse V) :
    X.sign.terminal=V.sign.terminal ∧ Y.sign.terminal=W.sign.terminal := by
  have l := pulse_signal p
  refine ⟨signal_inj a r f q ?_,signal_inj b s g v ?_⟩
  · rcases t.1 with h|h
    · exact quiet_signal a r f h x
    rw [quiet_signal b s g h y] at l
    exact sub_right_inj.mp l
  rcases t.1 with h|h
  · rw [quiet_signal a r f h x] at l
    exact sub_left_inj.mp l
  exact quiet_signal b s g h y

theorem read_pulse (a : Badge.Good A X) (b : Badge.Good A Y) (r : Badge.Good A V) (s : Badge.Good A W)
    (f : X.face=V.face) (g : Y.face=W.face) (k : V.place.kind≠W.place.kind)
    (par : V.face.parity≠W.face.parity) (t : balanced V W)
    (tr : transit V W) (u : physical Y-physical X=physical W-physical V) (p : pulse Y-pulse X=pulse W-pulse V) :
    address Y-address X=address W-address V ∧ shown Y-shown X=shown W-shown V := by
  have q := depart_read a b r s f g tr u
  have v := return_read a b r s f g tr u p
  have e := move_read f g u q v
  refine ⟨e,?_⟩
  have h : depthValue X=depthValue V ∧ depthValue Y=depthValue W :=
    same_digits a b r s f g t p
  have x := same_count a b r s f g k t.2.1 h.1 h.2 e
  have y := same_count b a s r g f k.symm t.2.2 h.2 h.1
    (by simpa only [neg_sub] using congrArg Neg.neg e)
  have l := signal_pair a b r s f g t x y q v p
  have u : beaconBit X=beaconBit V := by
    simpa only [Pi.sub_apply,beacon,showAt,f,g,ite_true,ite_eq_right par,sub_right_inj]
      using congrFun (pulse_beam p) V.face.parity
  have v : beaconBit Y=beaconBit W := by
    simpa only [Pi.sub_apply,beacon,showAt,f,g,ite_true,ite_eq_right par.symm,sub_left_inj]
      using congrFun (pulse_beam p) W.face.parity
  rw [read_beacon f x l.1 u,read_beacon g y l.2 v]

theorem kind_two_high (a : Badge.Good A X) (k : X.place.kind=2) : 0<X.place.level := by
  rcases a.place with ⟨p,h,o,t⟩|⟨j,h,o,t⟩
  · rw [o] at k ⊢
    change p.fromKind=2 at k
    change 0<p.fromLevel
    have := h.legal.level
    unfold fromKind at k
    unfold fromLevel
    split_ifs at * <;> omega
  rw [o] at k
  change kind c.k j=2 at k
  unfold kind at k
  split_ifs at k <;> omega

theorem single_term (a : Badge.Good A X) (r : Badge.Good A V) (f : X.face=V.face)
    (e : physical X=physical V) (k : V.place.kind=2) : X.sign.terminal=V.sign.terminal := by
  have x : X.place.kind=2 := (congrArg Face.kind f).trans k
  have l : X.place.level=V.place.level := congrArg Face.level f
  have z := kind_two_high r k
  set i := V.place.level-1
  have h := congrFun e i
  rw [term_slot a x (by omega),term_slot r k (by omega)] at h
  exact trits_inj (neg_inj.mp h)

theorem static_pulse (a : Badge.Good A X) (r : Badge.Good A V) (f : X.face=V.face)
    (e : physical X=physical V) (p : pulse X=pulse V) :
    address X=address V ∧ shown X=shown V := by
  have q := single_term a r f e
  have h : address X=address V := by
    rw [physical,physical,same_shadow f q] at e
    exact sub_left_inj.mp e
  refine ⟨h,?_⟩
  have u : depthValue X=depthValue V := by
    apply trits_inj
    funext j
    simpa only [pulse_long] using congrFun (congrFun p (j%4/2)) (4*(j/4)+j%2)
  have w : signalCurve X=signalCurve V := by
    funext j
    simpa only [pulse_curve] using congrFun (congrFun p (j%2)) (4*(j/2)+2)
  have k : X.place.kind=V.place.kind := congrArg Face.kind f
  have l : X.place.level=V.place.level := congrArg Face.level f
  have z : X.sign.count=V.sign.count := by
    by_cases v : V.place.kind=0
    · have m : placeAt X.place V.place.level=placeAt V.place V.place.level :=
        trits_inj (congrFun h V.place.level)
      simpa only [placeAt,l,ite_true,place_values a,place_values r,k,v,
        ite_eq_left (show 0≤2 by decide)] using m
    simpa only [depthValue,k,ite_eq_right v] using u
  refine read_beacon f z (signal_inj a r f q w) ?_
  funext j
  simpa only [pulse_old,beacon,showAt,f,ite_true] using congrFun (congrFun p V.face.parity) (4*j+3)

theorem pulse_copy (f : X.face=V.face) (h : X.B X.face.phase=V.B V.face.phase)
    (s : X.sign=V.sign) : pulse X=pulse V := by
  have k : X.place.kind=V.place.kind := congrArg Face.kind f
  have y : beaconBit X=beaconBit V := by
    funext i
    rw [beaconBit,beaconBit,h,s]
  funext i j
  rw [pulse,pulse,beacon,beacon,y,f,signalCurve,signalCurve,depthValue,depthValue,k,s]

theorem logs_short (X : Badge) : trimmed 4 (records X) := by
  intro i l
  unfold records Copies.logs
  split_ifs <;> first | omega | rfl

theorem stubs_short (X : Badge) : trimmed 4 (stubs X) := by
  intro i l
  exact ite_eq_right (by omega)

theorem merged_short (X : Badge) : trimmed 4 (merged X) :=
  (logs_short X).sub (stubs_short X)

theorem read_joined (a : X.time%4=i%4) :
    records X=X.log.page.logs i ∧ stubs X=X.log.page.receipts i := by
  constructor
  · funext j
    rw [records,Copies.logs,Copies.logs,show (X.time+3)%4=(i+3)%4 by omega,
      show (X.time+2)%4=(i+2)%4 by omega]
  funext j
  rw [stubs,Copies.receipts,Copies.receipts,show (X.time+1)%4=(i+1)%4 by omega]

theorem near.common (e : near i j) : ∃ k, fitsAt i k ∧ fitsAt j k := by
  unfold near at e
  exact ⟨max 1 (min i j),by unfold fitsAt;omega,by unfold fitsAt;omega⟩

theorem Difference.split (e : Difference c d X Y V W) (l : Sufficient A d)
    (a : Badge.Good A X) (b : Badge.Good A Y) (r : Badge.Good A V) (s : Badge.Good A W)
    (p : X.place.level=V.place.level) (q : Y.place.level=W.place.level)
    (s1 : X.time%4=V.time%4) (s2 : Y.time%4=(V.time+1)%4) (s3 : W.time%4=(V.time+1)%4)
    (f : X.face=V.face) (g : Y.face=W.face) (bal : balanced V W)
    (kd : V.place.kind≠W.place.kind) (par : V.face.parity≠W.face.parity)
    (adj : near V.place.level W.place.level) (tr : transit V W)
    {u : Write} (actual : Ledger.Shift V.log.page W.log.page u) : SameStep c X Y V W := by
  set i := max 1 (max V.place.level W.place.level-1)
  have t : fitsAt V.place.level i := by unfold fitsAt;unfold near at adj;omega
  have u : fitsAt W.place.level i := by unfold fitsAt;unfold near at adj;omega
  have a1 : V.place.kind=2 → i≤max 1 (V.place.level-1) := by
    intro k
    have := (tr.1 k).2.1
    omega
  have a2 : W.place.kind=2 → i≤max 1 (W.place.level-1) := by
    intro k
    have := (tr.2 k).2.1
    omega
  have x : X.place.kind=V.place.kind := congrArg Face.kind f
  have w : Y.place.kind=W.place.kind := congrArg Face.kind g
  obtain ⟨base,h⟩ := Difference.iff.mp e
  obtain ⟨o,k⟩ := ((l _ b i (q.symm ▸ u) (by rwa [w,q])).sub
    (l _ a i (p.symm ▸ t) (by rwa [x,p]))).read ((l _ s i u a2).sub (l _ r i t a1)) h
  simp only [temporary,packet_sub] at k
  obtain ⟨y,z,m⟩ := unpacket ((pulse_trimmed _).sub (pulse_trimmed _))
    ((merged_short _).sub (merged_short _)) ((pulse_trimmed _).sub (pulse_trimmed _))
    ((merged_short _).sub (merged_short _)) k
  obtain ⟨baseIndex,signals⟩ := read_pulse a b r s f g kd par bal tr o y
  obtain ⟨x₁,x₂⟩ := read_joined s1
  obtain ⟨y₁,y₂⟩ := read_joined s2
  obtain ⟨w₁,w₂⟩ := read_joined s3
  unfold merged at z
  rw [x₁,x₂,y₁,y₂,w₁,w₂] at z
  have candidate := joined_shift (x:=X.log.page) (y:=Y.log.page) (t:=V.time) actual z m
  have both := paired_delta actual candidate V.time
  refine ⟨base,baseIndex,o,signals,y,?_,?_,m⟩
  · rw [x₁,y₁,w₁]
    exact both.1
  rw [x₂,y₂,w₂]
  exact both.2

theorem Sufficient.raw (l : Sufficient A d) (a : Badge.Good A X) (b : Badge.Good A Y)
    (time : X.time=Y.time) (f : X.face=Y.face) (e : printAt c d X=printAt c d Y) :
    address X=address Y ∧ shown X=shown Y ∧ records X=records Y ∧ stubs X=stubs Y := by
  have p : X.place.level=Y.place.level := congrArg Face.level f
  set i := max 1 (X.place.level-1)
  have t : fitsAt X.place.level i := by unfold fitsAt;omega
  have h : combine d (physical X) (temporary X)=combine d (physical Y) (temporary Y) :=
    congrArg (fun a : Display => a.2.2.2) e
  obtain ⟨o,k⟩ := (l _ a i t (fun _ => le_rfl)).read (l _ b i (p ▸ t) (by rw [←p];exact fun _ => le_rfl)) h
  obtain ⟨v,j,_⟩ := unpacket (pulse_trimmed _) (merged_short _) (pulse_trimmed _) (merged_short _) k
  obtain ⟨l₁,l₂⟩ := read_joined (X:=X) (i:=Y.time) (by rw [time])
  unfold merged at j
  rw [l₁,l₂] at j
  have h := joined_same (x:=X.log.page) (y:=Y.log.page) (t:=Y.time) j
  obtain ⟨d0,u⟩ := static_pulse a b f o v
  rw [l₁,l₂]
  exact ⟨d0,u,h⟩

end
end Barrier.Lift.Wiring
