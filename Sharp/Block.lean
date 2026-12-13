import Sharp.Program

open CoefficientTwoPrecision
open PositiveParking LiteralState StationaryCircle StationaryUpdate LiteralSchedule PositiveSchedule
open TargetTrace ClosedTrace FiniteRoles BatchSafety RobustMatching NormalContour
open SourceAlphabet SourceFamilyAdapter SourceAdvancement SourceUniverse
open SuperpermutationUpperBound
open Finset
namespace TwoErasures

variable {M k R : ℕ} {controls old : List ℕ}


open ContourCollection

theorem Family.assemble (d : Site M k controls old) (hk : 4 ≤ k) (hm : 2*k ≤ M)
    (div : k+1 ∣ M) {T : Finset (Seed k)} (f : Family M k R T) :
    ∃ F : List (SourceContour (controls++old) (M+k-1)),
      (∀ row ∈ sourceRows F, InsertionAbove controls old row.base) ∧
      (sourceRows F).Pairwise (fun row other => ¬CyclicEq row.base other.base) ∧
      (sourceRows F).length=T.card*mass M k ∧
      ((sourceRows F).map Row.charge).sum=T.card*(2*k*M) ∧
      (circles F).length ≤ T.card*(2*k^2) := by
  let _ : NeZero M := ⟨by omega⟩
  choose C hc using fun i : T => program d hk hm div (f.valid _ i.property) i.val.2
  refine ⟨collection T C,collection_insertion _ _ controls old (fun i => (hc i).inserted),?_,?_,?_⟩
  · apply collection_distinct _ _ (fun i => (hc i).simple)
    intro i j ne x hx y hy cyc
    obtain ⟨n,hn,a,eq⟩ := (hc i).locateRow _ hx
    obtain ⟨m,hm',b,eq'⟩ := (hc j).locateRow _ hy
    rw [eq,eq'] at cyc
    apply ne
    apply Subtype.ext
    exact f.unique _ i.property _ j.property n hn m hm'
      (real_collision (by omega) (f.valid _ i.property) (f.valid _ j.property)
        d.test d.bg d.emb d.bi d.ei d.bt d.et a b cyc)
  · have eq := collection_forall T C (fun D => D.rows.length=mass M k) (fun i => (hc i).length)
    rw [ContourAggregation.rows_length,List.map_congr_left eq,List.map_const',List.sum_replicate,
      collection_length,smul_eq_mul]
  exact collection_counts T C (k+1) M
    (fun i => (hc i).charge.trans (by rw [Nat.add_sub_cancel]; ring)) (fun i => (hc i).ports)
#print axioms TwoErasures.Family.assemble

theorem site_exists (a : old.length=M) (b : controls.length=k+1) (pos : 0 < M)
    (nd : (controls++old).Nodup) (fresh : 9 ∉ controls++old) :
    Nonempty (Site M k controls old) := by
  subst M
  let f : Role k ≃ Fin controls.length :=
    (finSuccEquiv k).symm.trans (finCongr b.symm)
  obtain ⟨dc,dx,joint⟩ := List.nodup_append.mp nd
  refine ⟨⟨pos,nd,fresh,old.get,fun c => controls.get (f c),
    fun _ _ h => dx.get_inj_iff.mp h,
    fun _ _ h => f.injective (dc.get_inj_iff.mp h),?_,?_,fun c => List.get_mem _ _,?_⟩⟩
  · exact fun c i => joint _ (List.get_mem _ (f c)) _ (List.get_mem _ i)
  · intro x
    rw [List.mem_append,or_comm,List.mem_iff_get,List.mem_iff_get]
    refine or_congr_right ⟨?_,fun ⟨c,e⟩ => ⟨f c,e⟩⟩
    rintro ⟨i,e⟩
    exact ⟨f.symm i,by rwa [f.apply_symm_apply]⟩
  rw [List.map_get_finRange,List.filter_eq_self.mpr]
  · exact CyclicEq.refl (List.ne_nil_of_length_pos pos)
  intro x hx
  exact decide_eq_true (fun h => joint _ h _ hx rfl)
#print axioms TwoErasures.site_exists

open StageState SuperpermutationUpperBound43586371

/-- Specialization of StageSourceCertificate.alphabet_data and the canonical width block. -/

theorem Family.block (hk : 4 ≤ k) (hm : 2*k ≤ M) (div : k+1 ∣ M)
    {T : Finset (Seed k)} (f : Family M k R T) (S : BuiltStage M) :
    ∃ B : Block S (k+1), B.sourceRows=T.card*mass M k ∧
      B.sourceCharge=T.card*(2*k*M) ∧ B.advancedCircles ≤ T.card*(2*k^2) := by
  let fresh := freshExtra M k++[S.z]
  let next := M+k+3
  have ok := letOK_fresh S.labels S.size k
  have nd := ok.nodup
  have nine := ok.nine
  have ten := ok.ten
  have eq : freshExtra M k ++ S.z::S.A0 = fresh++S.A0 := by
    simp only [fresh,List.append_assoc,List.singleton_append]
  rw [eq] at nd nine ten
  have len : fresh.length=k+1 := by simp [fresh]
  have size : (fresh++S.A0).length=M+k-1+2 := by rw [List.length_append,len,S.size]; omega
  have f9 : 9∉fresh++S.A0 := fun h => nine (List.mem_cons_of_mem _ h)
  have f10 : 10∉fresh++S.A0 := fun h => ten (List.mem_cons_of_mem _ h)
  have next9 : next≠9 := fun h => nine (List.mem_cons.mpr (Or.inl h.symm))
  obtain ⟨avoid,different⟩ := List.nodup_cons.mp nd
  obtain ⟨d⟩ := site_exists S.size len (by omega) different f9
  obtain ⟨F,above,simple,massEq,charge,cost⟩ := f.assemble d hk hm div
  have old9 : 9∉S.A0 := fun h => f9 (List.mem_append_right _ h)
  let B : Block S (k+1) := CanonicalSourceFamily.widthBlock S.A0 fresh next (M+k-1)
    d.oldpos different old9 size (by omega) avoid next9 f10 F above simple
  refine ⟨B,massEq,charge,?_⟩
  exact (circles_length F).symm.le.trans cost
#print axioms TwoErasures.Family.block
end TwoErasures
