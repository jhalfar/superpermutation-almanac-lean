-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.RequestBatches

/-! The values on any admissible transfer belong to the indicated
finite packet sets. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096
open Finset
variable {K : Arity} {c : Config} {d b : Width} {X Y : Badge}
  {i j k h r n m : ℕ} {p q : Job} {w v : Demand} {z : Box}

local instance : Nonempty Signature := ⟨⟨0,0,0⟩⟩

theorem tree_diagram (e : TreeTransfer K c p h X Y w) : diagram (p.box h).child X Y := by
  have t := e.job.legal.kind
  rcases (show p.op=0 ∨ p.op=1 ∨ p.op=2 ∨ p.op=3 by omega) with a|a|a|a
  · exact ⟨0,X.sign.count,by decide,.inl rfl,by
      simp [decodeMark,e.pre.2,e.post.2,firstSig,lastSig,source,target,fromCount,toCount,box,oldR,newR,a]⟩
  · exact ⟨1,X.sign.count,by decide,.inl rfl,by
      simp [decodeMark,e.pre.2,e.post.2,firstSig,lastSig,source,target,fromCount,toCount,oldR,newR,a]⟩
  · exact ⟨2,X.sign.count,by decide,.inl rfl,by
      simp [decodeMark,e.pre.2,e.post.2,firstSig,lastSig,source,target,fromCount,toCount,box,oldR,newR,a]⟩
  exact ⟨3,X.sign.terminal,by decide,.inr (.inr rfl),by
    simp [decodeMark,e.pre.2,e.post.2,firstSig,lastSig,source,target,fromCount,toCount,box,oldR,newR,a]⟩

theorem single_diagram {child : ℕ}
    (h : (X.sign.terminal≤1 ∧ Y.sign.count=0 ∧ Y.sign.terminal=0) ∨
      (Y.sign.terminal≤1 ∧ X.sign.count=0 ∧ X.sign.terminal=0)) : diagram child X Y := by
  have identify : ∀ s : Signature, (⟨s.count,s.terminal,s.lamp⟩:Signature)=s := fun _ => rfl
  rcases h with ⟨t,y,r⟩|⟨t,x,r⟩
  · rcases (show X.sign.terminal=0 ∨ X.sign.terminal=1 by omega) with a|a
    · exact ⟨1,X.sign.count,by decide,.inl rfl,by
        simpa [decodeMark,a,y,r] using congrArg₂ Prod.mk (identify X.sign) (identify Y.sign)⟩
    exact ⟨4,X.sign.count,by decide,.inl rfl,by
      simpa [decodeMark,a,y,r] using congrArg₂ Prod.mk (identify X.sign) (identify Y.sign)⟩
  rcases (show Y.sign.terminal=0 ∨ Y.sign.terminal=1 by omega) with a|a
  · exact ⟨5,Y.sign.count,by decide,.inr (.inl rfl),by
      simpa [decodeMark,a,x,r] using congrArg₂ Prod.mk (identify X.sign) (identify Y.sign)⟩
  exact ⟨6,Y.sign.count,by decide,.inr (.inl rfl),by
    simpa [decodeMark,a,x,r] using congrArg₂ Prod.mk (identify X.sign) (identify Y.sign)⟩

theorem tail_diagram (e : EndTransfer c i X Y w) (child : ℕ) : diagram child X Y := by
  apply single_diagram
  rw [e.pre.2,e.post.2,Config.mark,Config.mark,signature,signature]
  by_cases q : commit (i+1)
  · have g : ¬commit i := by unfold commit at *;omega
    have d : i≠0 := by unfold commit at q;omega
    rw [ite_eq_right g,ite_eq_left q]
    exact .inr ⟨Clock.carry_le _ _,ite_eq_right d,rfl⟩
  rw [ite_eq_right q,ite_eq_right (Nat.succ_ne_zero i)]
  refine .inl ⟨?_,rfl,rfl⟩
  split
  · exact Clock.carry_le _ _
  exact Nat.zero_le _

theorem packet_short (x : Badge.Good (stock K c) X) (a : Sized K c d b)
    (t : X.place.level≤h) : short (hidden X) (width h) := by
  refine (options_length x.B (stages_mem a x)).extend ?_
  change width X.place.level≤width h
  unfold width
  omega

theorem packet_mem (a : Sized K c d b) (x : Badge.Good (stock K c) X) (y : Badge.Good (stock K c) Y)
    (u : X.place.level≤h) (v : Y.place.level≤h) {child : ℕ} (p : diagram child X Y) :
    ((hidden X,X.sign),(hidden Y,Y.sign))∈packets (b h) h child := by
  obtain ⟨q,r,l,s,t⟩ := p
  have g : 3^b X.place.level ≤ 3^b h := Nat.pow_le_pow_right (by decide) (a.mono u)
  have f : 3^b Y.place.level ≤ 3^b h := Nat.pow_le_pow_right (by decide) (a.mono v)
  have r0 : r<3^b h := by
    rcases s with rfl|rfl|rfl
    · exact (bounds_sign a x).1.trans_le g
    · exact (bounds_sign a y).1.trans_le f
    exact (bounds_sign a x).2.trans_le g
  refine mem_image.mpr ⟨(hidden X,hidden Y,q,r,X.sign.lamp,Y.sign.lamp),?_,?_⟩
  · simp only [mem_product,mem_range,string_mem,mem_univ,and_true]
    exact ⟨packet_short x a u,packet_short y a v,l,r0⟩
  simp only [recipe,t]

theorem notes_mem {r : Record} (q : inRange k j r) (l : j≤h) : r∈notes h := by
  have t := (note_limit q).extend (Nat.add_le_add_right (Nat.div_le_div_right l) 9)
  exact mem_image.mpr ⟨_,string_mem.mpr t,Function.leftInverse_invFun code_injective _⟩

theorem demand_mem (x : Badge.Good (stock K c) X) (y : Badge.Good (stock K c) Y)
    (u : X.place.level≤h) (v : Y.place.level≤h) (p : Apply X.time X.log Y.log w) :
    w∈demands h := by
  have m := p.slots.read
  have e : w.page∈edits h := by
    refine mem_image.mpr ⟨(w.page.fresh,w.page.retire,w.page.erase),?_,rfl⟩
    simp only [mem_product,m.new,m.retired,m.erased]
    exact ⟨notes_mem y.copies.1 v,notes_mem x.copies.2.1 u,notes_mem x.copies.2.2 u⟩
  rw [demands,mem_image]
  refine ⟨(w.page,w.amount),?_,rfl⟩
  simp only [mem_product,mem_univ,and_true]; exact e

def packet (X Y : Badge) (w : Demand) : Batch :=
  (X.time,(hidden X,X.sign),(hidden Y,Y.sign),w)

theorem batch_mem (a : Sized K c d b) (x : Badge.Good (stock K c) X) (y : Badge.Good (stock K c) Y)
    (u : X.place.level≤h) (v : Y.place.level≤h) (p : Apply X.time X.log Y.log w)
    {child : ℕ} (s : diagram child X Y) :
    packet X Y w∈batches b h child := by
  refine mem_image.mpr ⟨(X.time,((hidden X,X.sign),(hidden Y,Y.sign)),w),?_,rfl⟩
  simp only [mem_product]
  exact ⟨mem_times.mpr x.time,packet_mem a x y u v s,demand_mem x y u v p⟩

end
end Barrier.Lift.Wiring
