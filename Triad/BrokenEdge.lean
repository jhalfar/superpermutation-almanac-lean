-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.CostsUnion

/-! The probability bound for one edge of the actual layout,
including all its boxes, all sections and all possible tags. -/
namespace Barrier.Lift.Growth
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring _root_.Barrier.Lift.Layout
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
open Sampling
variable {S H n j i k l h g t B D L : ℕ} {b d m : Width} {K : Arity} {c : Config}
  {a : Branch} {z : Box} {u : Display} {r : Rates}

def edgePrice (S B H h : ℕ) :=
  if h=H then upper S h+(4*(B+(11*S+251))+B/30-700) else upper S h+h+4
def testPrice (S B H h : ℕ) :=
  edgePrice S B H h + Layout.Compact.volume h (upper S h)+tests S B H h

theorem ordinary_price (v : Reach S B H) (p : 1 ≤ h) (q : h < H) :
    10*(testPrice S B H h+96) ≤459*(tests S B H h-tests S B H (h-1)) := by
  have a := v.base
  rw [testPrice,edgePrice,ite_eq_right q.ne,upper_at _ p]
  by_cases z : h=1
  · rw [z,show 1-1=0 by decide,tests_one v.high,tests,ite_eq_left rfl,depths_one,paddedWidth,cap,ite_eq_right (by decide : ¬4≤1),Layout.Compact.volume,Layout.Compact.rebate,ite_eq_left (by decide : 1≤2)]
    omega
  rw [tests,ite_eq_right (by omega : h≠0),ite_eq_left q]
  rw [tests,ite_eq_right (by omega : h-1≠0),ite_eq_left (by omega : h-1 < H)]
  have l := Calibrate.estimate a (by omega : 2≤h)
  omega

theorem top_price (v : Reach S B H) :
    10*(testPrice S B H H+192) ≤459*(tests S B H H-tests S B H (H-1)) := by
  have p := v.pos
  have t := v.high
  have l := Calibrate.last v
  unfold Calibrate.bill Calibrate.finalCount at l
  rw [testPrice,edgePrice,ite_eq_left rfl]
  rw [tests,ite_eq_right (by omega : H≠0),ite_eq_right (lt_irrefl H)]
  rw [tests,ite_eq_right (by omega : H-1≠0),ite_eq_left (by omega : H-1 < H)]
  rw [upper_at _ p]
  unfold Calibrate.finalCount
  have big := v.large
  omega

namespace Ticketed
variable {F : Ticketed S g n i t} {μ : Lottery (Sampling.Field g F.s)}

abbrev menu (F : Ticketed S g n i t) := sections F.K F.c (digits S F.B F.H) (upper S)
abbrev faults (F : Ticketed S g n i t) (h : ℕ) := broken F.rooms.P (upper S) h

theorem card_places (q : z.height≤F.H) :
    (places F.rooms.P z).card=tests S F.B F.H z.height-tests S F.B F.H (z.height-1) :=
  depth_count (tests_mono (B:=F.B) F.track.base F.H q)

variable (tune : Accuracy S L t D) (fine : 46≤D)
    (share : Proportions r L i) (e : IID (r.cell F.s (k+3)) μ)
include tune fine share e

theorem few (p : z∈boxes F.K F.H (upper S)) (q : u∈F.menu z) (x : Tag F.s) :
    μ.prob (scarce F.rooms.P z u x)≤1/3^(testPrice S F.B F.H z.height) := by
  obtain ⟨l,v,_⟩ := boxes_iff.mp p
  refine e.nine (places F.rooms.P z) (point F.rooms.P z u x)
    (fun _ _ => struck_depends _ _ _ _ _) (depth_apart _ _ _ _) (D:=D) (k:=quota F.rooms.P z) fine ?_ ?_
  · intro j m
    have b : Layout.band (tests S F.B F.H) z j.val := (mem_filter.mp m).2
    exact tune.failure share e (tests_size (B:=F.B) (H:=F.H) tune.start l v).1 (l:=Triad.key x j) b.2
      (fun k => by
        have a := F.rooms.raw (l:=(Triad.key x j,k)) p q b
        rw [_root_.Barrier.Lift.Layout.costAt,tests_one F.track.toReach.high,
          show 2*(S-15)+93=2*S+63 by have := F.track.base;omega] at a
        exact a) (x j)
  rw [card_places v]
  rcases v.eq_or_lt with r|r
  · have t : quota F.rooms.P z = 4 := by
      unfold quota
      rw [r]
      exact ite_eq_right (lt_irrefl _)
    rw [t,r]
    exact top_price F.track.toReach
  have t : quota F.rooms.P z = 2 := by
    have u := top_price F.track.toReach
    have x := tests_mono (B:=F.B) F.track.base F.H (by omega : z.height ≤ F.H-1)
    have g : tests S F.B F.H z.height < tests S F.B F.H F.H := by omega
    exact ite_eq_left g
  rw [t]
  exact ordinary_price F.track.toReach l r

theorem one_edge (p : 1 ≤ h) (q : h ≤ F.H) (v : a∈edges F.K F.H h) :
    μ.prob (F.faults h a)≤1/3^(edgePrice S F.B F.H h) := by
  let all := bundle F.K F.c (digits S F.B F.H) (upper S) h a
  let R := all.filter (fun y => y.1∈localBoxes (upper S) h a ∧ y.2∈F.menu y.1)
  let E (y : Box × Display) (W : Sampling.Field g F.s) :=
    ∃ x∈(univ : Finset (Tag (tests S F.B F.H h))), scarce F.rooms.P y.1 y.2 (spread F.s x) W
  have bound : R.card ≤ 3^Layout.Compact.volume h (upper S h) :=
    Layout.Compact.active_card F.rooms.dims p q (Calibrate.upper_charged F.track.base p)
  have size : (univ : Finset (Tag (tests S F.B F.H h))).card≤3^(tests S F.B F.H h) := by
    simp only [card_univ,Triad.Tag,Color,Fintype.card_fun,Fintype.card_fin,Nat.le_refl]
  let price := edgePrice S F.B F.H h + Layout.Compact.volume h (upper S h)
  have cost (y : Box × Display) (m : y∈R) : μ.prob (E y)≤1/3^price := by
    obtain ⟨r,l,u⟩ := mem_filter.mp m
    have b : y.1∈boxes F.K F.H (upper S) :=
      mem_biUnion.mpr ⟨_,mem_Icc.mpr ⟨p,q⟩,mem_biUnion.mpr ⟨_,v,l⟩⟩
    refine digit_union μ _ (fun x => scarce F.rooms.P y.1 y.2 (spread F.s x)) size (n:=testPrice S F.B F.H h) ?_ ?_
    · unfold testPrice price
      omega
    intro x _
    have w := few tune fine share e b u (spread F.s x)
    rwa [bundle_level r] at w
  refine le_trans ?_ (digit_union μ R E bound (by unfold price;omega) cost)
  apply μ.prob_mono
  rintro X ⟨z,l,u,y,x,f⟩
  have m : u∈F.menu z := (section_iff F.rooms.dims).mpr y
  have b : (z,u)∈R := mem_filter.mpr ⟨bundle_mem l m,l,m⟩
  refine ⟨_,b,?_⟩
  have w : ∃ t∈(univ : Finset (Tag (tests S F.B F.H z.height))), scarce F.rooms.P z u (spread F.s t) X :=
    ⟨crop (F.rooms.P.limit z.height) x,mem_univ _,crop_scarce f⟩
  rw [(local_iff.mp l).1] at w
  exact w

end Ticketed
end
end Barrier.Lift.Growth
