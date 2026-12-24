-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.SupplyOdds

/-! Transfer from the option-valued random model to actual resident
identities. Equal tags on distinct letters cause no difficulty. -/
namespace Barrier.Sampling
noncomputable section
open Finset
open scoped Classical
open Triad Lift Triad.Cylinder.Banks
variable {g s t : ℕ} {U α : Type}
open Timeline.Job
variable {P : Plot U g s t} {z : Box} {u : U} {l : Block s} {c : Color}
  {X : Field g s} {k : ℕ} {r : Rates} {μ : Lottery (Field g s)}
variable {tag : α → Tag s} {W : Gaps α g} {M : Lift.Mask g}

structure Models (X : Field g s) (tag : α → Tag s) (W : Gaps α g) (M : Lift.Mask g) : Prop where
  view : ∀ j, tags (X j)=(W j).map tag
  hide : ∀ j, others (X j)=0 → M j=0

namespace Models
variable (e : Models X tag W M)
include e

theorem enough :
    (univ.filter (fun j => Alone (X j))).card≤(Gap.isolated W).card := by
  apply card_le_card
  intro j m
  have t := ((alone_iff _).mp (mem_filter.mp m).2).1
  rw [e.view,List.length_map] at t
  exact mem_filter.mpr ⟨mem_univ _,t⟩

theorem maps {j : Fin g} (h : Accept tag l (W j)) : Qualifies l (X j) := by
  obtain ⟨x,y,v,b⟩ := h
  exact ⟨tag x,tag y,by rw [e.view,v];rfl,b⟩

theorem marked {j : Fin g} {d : Bool} (h : scan d (request l c) (X j)) :
    ∃ x y, W j=[x,y] ∧ Fits tag l x y ∧ down (tag x l.level)=c := by
  obtain ⟨p,q,d,b,u⟩ := (shade_of_scan h).1
  rw [e.view] at d
  obtain ⟨x,v,o,rfl,a⟩ := List.map_eq_cons_iff.mp d
  obtain ⟨y,w,m,rfl,f⟩ := List.map_eq_cons_iff.mp a
  obtain rfl := List.map_eq_nil_iff.mp f
  exact ⟨x,y,by rw [o,m],b,u⟩

theorem read_color {j : Fin t} {d : Bool} (h : mark d (batch P z u l j) l c X) :
    (∃ i, P.pick (P.flags tag W) (z,u,l,j) i ∧ (d=true → M i=0)) ∧
      P.paint tag W z (u,l,j)=c := by
  obtain ⟨i,m,v,q⟩ := h
  obtain ⟨x,y,b,f,d⟩ := e.marked v
  have a : P.pick (P.flags tag W) (z,u,l,j) i := by
    refine ⟨mem_filter.mpr ⟨m,(Plot.test_of m).mpr ⟨x,y,b,f⟩⟩,?_⟩
    intro k l
    obtain ⟨n,w⟩ := mem_filter.mp l
    exact le_of_not_gt (fun r => q _ n r (e.maps ((Plot.test_of n).mp w)))
  refine ⟨⟨_,a,fun p => e.hide _ ((shade_of_scan v).2 p)⟩,?_⟩
  rw [Plot.paint,a.read b]
  exact d

theorem wins {j : Fin s} {x : Tag s} (h : struck P z u (Triad.key x j) (x j) X) :
    j∈P.wins tag W M z u x := by
  obtain ⟨cover,all,b,⟨w,q⟩,d⟩ := h
  let path := invPath (Panel.path (P.paint tag W z) u x) j
  have paint {b : Fin 27} {v : Tape (t/27)} {r : Bool}
      (a : prints P z u (Triad.key x j) b r v X) : line path b=v := by
    funext k
    change opp (P.paint tag W z (u,Triad.key x j,pin b k))=v k
    rw [(e.read_color (a k (mem_univ _))).2,opp_opp]
  refine mem_filter.mpr ⟨mem_univ _,?_,b,?_,?_⟩
  · intro k
    let r : Fin 27 := ⟨k.val%27,by omega⟩
    let l : Fin (t/27) := ⟨k.val/27,by omega⟩
    have eq : k=pin r l := by
      apply Fin.ext
      dsimp only [pin,r,l]
      omega
    obtain ⟨v,p⟩ := all r
    obtain ⟨i,a,_⟩ := (e.read_color (p l (mem_univ _))).1
    change ∃ i, P.pick (P.flags tag W) (z,u,Triad.key x j,k) i
    rw [eq]
    exact ⟨i,a⟩
  · intro k m
    change k∈Cylinder.watch (line path b) at m
    rw [paint q] at m
    obtain ⟨i,a,t⟩ := (e.read_color (q k (mem_univ _))).1
    exact ⟨i,a,t (decide_eq_true ⟨rfl,m⟩)⟩
  intro r hr
  obtain ⟨v,m,p⟩ := d r hr
  change line path r ∉ Cylinder.loss (t/27) (opp (x j))
  rwa [paint p]

end Models
end
end Barrier.Sampling
