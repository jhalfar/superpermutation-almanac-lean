-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.RecoverDisplay

/-! The header and parked phases alone locate both active levels.
Apply that first with zero temporary copies. Only then separate
the address and reveal the actual signatures. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096
variable {K : Arity} {c : Config} {A : Stock K c} {X Y V W : Badge}
  {i j k h r n m : ℕ} {p q : Job} {w v : Demand} {z : Box}

variable {d : Width}

def tagOf (a : Badge.Good A X) : Marker.Tag Signature :=
  ⟨X.face,X.B,X.sign,A.live _ a.B⟩

def hidden (X : Badge) := X.B X.face.phase

structure Next (V W : Badge) : Prop where
  time : W.time=(V.time+1)%64
  kind : V.place.kind≠W.place.kind
  paint : Marker.pigment V.place.kind≠Marker.pigment W.place.kind
  phases : W.B=V.B
  levels : near V.place.level W.place.level
  aligned : balanced V W
  flow : transit V W

def tailFace (V W : Badge) := faceAt (V.time+1) W.place

abbrev Moved (a : Badge.Good A X) (b : Badge.Good A Y) (V W : Badge)
    (enc : Phase → Stream → Signature → Stream) :=
  Move enc (tagOf a) (tagOf b) V.face (tailFace V W) (hidden V) (hidden W) V.sign W.sign

theorem Next.swap (e : Next V W) :
    park W.face W.B-park V.face V.B=incAt V.face.phase (hidden V)-incAt W.face.phase (hidden W) := by
  funext i
  have h : V.face.phase≠W.face.phase := fun t => e.kind (congrArg Prod.fst t)
  by_cases t : i=V.face.phase
  · simp only [t,Pi.sub_apply,park,incAt,ite_true,ite_eq_right h,hidden,e.phases,sub_zero]
  by_cases u : i=W.face.phase
  · simp only [u,Pi.sub_apply,park,incAt,ite_true,ite_eq_right h.symm,hidden,e.phases]
  simp only [Pi.sub_apply,park,incAt,ite_eq_right u,ite_eq_right t,e.phases,sub_self]

theorem Main.move (b : Main c X Y V W) (t : Next V W) (x : Badge.Good A X) (y : Badge.Good A Y)
    (enc : Phase → Stream → Signature → Stream)
    (m : showAt Y.face (enc Y.face.phase (hidden Y) Y.sign) -
      showAt X.face (enc X.face.phase (hidden X) X.sign) =
      showAt W.face (enc W.face.phase (hidden W) W.sign) -
      showAt V.face (enc V.face.phase (hidden V) V.sign)) : Moved x y V W enc := by
  refine ⟨t.kind,rfl,?_,fun i => congrFun (b.latent.trans t.swap) i,?_⟩
  · have l : W.face.label=(tailFace V W).label := by
      simp only [Face.label,Badge.face,faceAt,tailFace,t.time,Nat.mod_mod]
    intro i
    have h := b.label
    rw [l] at h
    obtain ⟨rx,ry⟩ := compact_pair (tagOf x) (tagOf y) V.face (tailFace V W)
      (hidden V) (hidden W) rfl t.paint h (b.latent.trans t.swap)
    change unit (tagOf y).face.label i - unit (tagOf x).face.label i = _
    rw [rx,ry]
  have eq : W.face.parity=(tailFace V W).parity := by
    change W.time%2=(V.time+1)%2
    have := t.time;omega
  have s : showAt W.face=showAt (tailFace V W) := by unfold showAt;rw [eq]
  rw [s] at m
  exact fun i => congrFun m i

theorem Difference.recover (e : Difference c d X Y V W) (l : Sufficient A d)
    (x : Badge.Good A X) (y : Badge.Good A Y) (a : Badge.Good A V) (b : Badge.Good A W)
    (t : Next V W) {u : Write} (actual : Ledger.Shift V.log.page W.log.page u) :
    SameStep c X Y V W ∧ Moved x y V W signCode := by
  have first : Moved x y V W (fun _ _ _ => 0) := by
    refine e.main.move t x y (fun _ _ _ => 0) ?_
    funext i; simp only [Pi.sub_apply,showAt,ite_self]
  have r := Move.phases first
  have hx : X.time%64=V.time%64 := congrArg Prod.fst first.headers.1
  have hy : Y.time%64=(V.time+1)%64 := congrArg Prod.fst first.headers.2
  have hw := t.time
  have tx : X.time=V.time := by have := x.time;have := a.time;omega
  have ty : Y.time=W.time := by have := y.time;omega
  have fx : X.face=V.face := by
    unfold Badge.face faceAt
    rw [tx,show X.place.kind=V.place.kind from congrArg Prod.fst r.1,
      show X.place.level=V.place.level from congrArg Prod.snd r.1]
  have fy : Y.face=W.face := by
    unfold Badge.face faceAt
    rw [ty,show Y.place.kind=W.place.kind from congrArg Prod.fst r.2,
      show Y.place.level=W.place.level from congrArg Prod.snd r.2]
  have par : V.face.parity≠W.face.parity := by
    change V.time%2≠W.time%2
    omega
  have g := e.split l x y a b (congrArg Prod.snd r.1) (congrArg Prod.snd r.2)
    (by omega) (by omega) (by omega) fx fy t.aligned t.kind par t.levels t.flow actual
  exact ⟨g,e.main.move t x y _ g.mark⟩

end
end Barrier.Lift.Wiring
