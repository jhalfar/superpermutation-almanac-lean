import Triad.ReserveTransfer
import Triad.Deviations

-- The exceptional event consumes only the inspected gaps. Keep the two total counts
-- in the fiber argument and release their cost on the unused gaps.
namespace Barrier.Sampling
noncomputable section
open Finset Nat
open scoped Classical
open Triad Lift Assemble Reserve
variable {α : Type} {g A b s i : ℕ} {a : List α}

theorem seen_counts {G I : α → Bool} {M : Plan α g} {W : Gaps α g}
    (m : Clean G M W) (p : apart I G) (q : (word M W).Perm a) (τ : α → Tag s)
    (u : (a.filter I).length=A) (w : (a.filter (other G I)).length=b) :
    aggregate (a.length+3) univ A b (observed I τ W) := by
  refine ⟨?_,?_,?_⟩
  · intro j _
    rw [observed,List.length_map]
    have := gap_size q j
    omega
  · simpa only [Reserve.residents,observed,observed_tags,List.length_map] using (census m p q).trans u
  have l : apart (other G I) G := by
    intro x t
    simp [other] at t
    exact t.1
  simp only [outsiders,observed,show ∀ j, others ((W j).map (item I τ))=((W j).filter (other G I)).length
    from fun j => observed_others I τ (m.2 j)]
  exact (census m l q).trans w

variable {B : ℕ → Type} {o : α} {F : Fleet α B} [Fintype (B i)]
variable {Q : (B i → Tag s) → Gaps (B i) g → Lift.Mask g → Prop}
  {r : Rates} {μ : Lottery (Field g s)}

theorem Census.counted (m : Census F a i g A b) (v : o∈a) (l : F.anchor o=true)
    (u : IID (r.cell s (a.length+3)) μ) (E : Field g s → Prop)
    (h : ∀ X τ W M, Models X τ W M → ¬E X → Q τ W M) :
    (g:ℝ)*(casesOf F a o i Q).card*mass r g A b s≤orderings g A b*μ.prob (fun Y => E Y ∧ aggregate (a.length+3) univ A b Y) := by
  rw [←root_count m.plain v l m.anchors m.letters m.outside,Nat.cast_mul,mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine by_labels μ _ _ (relation F i) _ (fun w => records F.anchor (F.belongs i) w.1)
    ?_ (fun _ t => rooted_bin v l (mem_product.mp (mem_filter.mp t).1).1)
    (fun _ t _ _ d _ => m.recover_pair (case_info v t).1 d)
  rintro ⟨D,τ⟩ y
  obtain ⟨p,w⟩ := case_info v y
  change D.Perm a at p
  change offTrack F i (Q τ) D at w
  obtain ⟨M,W,rfl,c,k⟩ := w
  refine ⟨observed (F.belongs i) (τ ∘ F.name i) W,flat c _ _,⟨?_,
    seen_counts c (F.away i) p _ m.letters m.outside⟩,
    u.observed_mass c (F.away i) p _ m.letters m.outside⟩
  exact by_contra fun l => k (h _ _ _ _ (observe_fleet F i W τ) l)

theorem Census.reserved (m : Census F a i g A b) (v : o∈a) (l : F.anchor o=true)
    (n : 2≤a.length) (f : 98*a.length≤100*g)
    (c : Composition r g A b a.length) (u : IID (r.cell s (a.length+3)) μ)
    (E Z : Field g s → Prop) {S : Finset (Fin g)} (use : Uses S E) (small : 2*S.card ≤ a.length+1)
    (w : 262144*(a.length:ℝ)^4*F.count*μ.prob E≤(F.count:ℝ)^9*faultCap) (t : 128*(a.length:ℝ)^5*F.count*μ.prob Z≤(F.count:ℝ)^9*faultCap)
    (h : ∀ X τ W M, Models X τ W M → ¬(E X ∨ Z X) → Q τ W M) :
    (F.count:ℝ)*(a.length:ℝ)^4*(∑ D∈orders a o, (Lottery.all (B i → Tag s)).prob
      (fun τ => offTrack F i (Q τ) D))≤(F.count:ℝ)^9*(faultCap*(volume a.length:ℝ)) := by
  rw [uniform_sum (orders a o) (fun D τ => offTrack F i (Q τ) D),
    m.wide,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  have z : (Sᶜ).card+S.card=g := by rw [card_compl_add_card,Fintype.card_fin]
  have extra := withheld u use (mul_nonneg (scale_pos A).le (scale_pos b).le)
    (c.reserved_price (k:=(Sᶜ).card) n f (by omega) (by omega))
  refine c.restricted_pair n (by omega) (μ.prob_pos _) ?_ (m.counted v l u (fun Y => E Y ∨ Z Y) h)
  refine c.bill (μ.prob_pos _) w t extra (two_events μ _ _ ?_) (μ.prob_pos _)
  rintro Y ⟨e,q⟩
  exact e.imp_left (fun y => ⟨y,q⟩)

end
end Barrier.Sampling
