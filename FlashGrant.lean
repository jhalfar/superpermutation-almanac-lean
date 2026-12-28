import FlashCuts

namespace SuperpermLowerBounds.Seven.Ports.Flash
open Diagram Packed
open Hinge (Own Words Group fullEnds)
open Braid (Admits starts)
open S (PermW DoorEq WLink)
open PS (Enc)

variable {enc : List ℕ → ℕ} {ci nxt key : ℕ → ℕ} {s3 s4 : ℕ → List ℕ}
    {jl : List ℕ} {st prev m : ℕ} {v last : List ℕ} {R used : Words}

theorem light_admit (E : Enc 7 enc ci nxt s3 s4 jl st)
    (hlast : PermW 7 last) (hv : PermW 7 v)
    (hu : ∀ w ∈ used, PermW 7 w)
    (own : Recent enc ci nxt prev last used)
    (fresh : ∀ w ∈ used, ∀ x ∈ v::R, ¬ w ~r x)
    (perm : ∀ w ∈ v::R, PermW 7 w) (door : (v::R).IsChain (DoorEq 7))
    (link : PS.LinkK 7 0 last v) (len : R.length ≤ 5)
    (clear : 0 = 0 → prev ≤ 4 → prev = 0 ∨ R.length = 3 → ¬ last ~r back v)
    (shift : true = true → R ≠ [] → ¬ v ~r K16.tau2 7 last)
    (allow : m / 2^R.length % 2 = 1) :
    Admits (fullEnds ci nxt s3 (starts key nxt s4 0))
      (choose (assemble ci nxt s3 (starts key nxt s4 0) (enc last)) prev m)
      (row ci nxt (enc v)) true prev 0 m R.length := by
  by_cases z : prev = 0
  · subst prev
    exact Braid.light_admit E hlast hv hu own.1
      (fun _ hw => fresh _ hw _ List.mem_cons_self) link len clear shift allow
  let a : Arc := ⟨row ci nxt (enc v),ci (enc v) == ci (nxt (enc last)),
    ci (enc last) == (shape ci nxt (enc v)).c5⟩
  let p := fullEnds ci nxt s3 (starts key nxt s4 0)
  let options := assemble ci nxt s3 (starts key nxt s4 0) (enc last)
  let xs := moves ci nxt s3 (enc last)
  let test := keep (ci (enc last)) (shape ci nxt (enc last)).c5
  have listed : a ∈ xs := List.mem_map_of_mem (E.s3_mem last v hlast hv (link.1 rfl))
  have bit : mask a true prev 0 m / 2^R.length % 2 = 1 :=
    right_bit E hlast hv len clear (K16.jsM_bit E (by decide) hlast hv allow shift)
  by_cases ok : test a = true
  · obtain ⟨g,mem,holds⟩ := Hinge.member p (List.mem_filter.mpr ⟨listed,ok⟩)
    refine ⟨g,?_,a,holds,rfl,bit⟩
    simp only [choose,beq_iff_eq,z,ite_false]
    split
    · exact mem
    split <;> exact List.mem_append_left _ mem
  have miss : ¬ (m == 32 || (prev ≤ 4 && (m &&& 23) == 0)) = true := by
    intro strict
    exact ok (remains E hlast hu own fresh perm door (clear rfl) (shift rfl)
      (long_target len allow strict))
  have freed : ci (enc last) ≠ a.row.keys.c0 := fun h =>
    fresh _ own.2.1 _ List.mem_cons_self (E.ci_inj _ _ hlast hv h)
  let rest := xs.filter (fun t => ci (enc last) != t.row.keys.c0 && !test t)
  have tail : a ∈ rest := List.mem_filter.mpr ⟨listed,
    Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr freed,by simpa using ok⟩⟩
  refine ⟨.one a,?_,a,rfl,rfl,bit⟩
  unfold choose
  rw [ite_eq_right (fun h => z (beq_iff_eq.mp h)),ite_eq_right miss]
  split
  · rename_i h
    have pos : 0 < R.length := by
      by_contra hm
      have empty : R.length = 0 := by omega
      rw [empty] at allow
      have zero := beq_iff_eq.mp h
      simp [zero] at allow
    have keepShift : (!a.shift) = true := by
      simp [a,avoid_shift E hlast hv (shift rfl) pos]
    exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨tail,keepShift⟩))
  exact List.mem_append_right _ (List.mem_map_of_mem tail)

end SuperpermLowerBounds.Seven.Ports.Flash
