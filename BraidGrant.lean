import BraidAdmit
import BraidStep

namespace SuperpermLowerBounds.Seven.Ports.Braid
open Diagram Packed
open Hinge (Orderly Returns Group sweep_returns Agrees Call fullEnds Words Own Visible Posts)
open S (PermW DoorEq WLink)
open PS (TRow Enc)

variable {enc : List ℕ → ℕ} {ci nxt key : ℕ → ℕ} {s3 s4 : ℕ → List ℕ}
    {jl : List ℕ} {st prev m e : ℕ} {js wide : Bool}
    {v last : List ℕ} {R used : Words} {fn : Call} {top occ : ℕ}
    {B : ByteArray} {p : Posts}

theorem light_admit (E : Enc 7 enc ci nxt s3 s4 jl st)
    (hlast : PermW 7 last) (hv : PermW 7 v)
    (hu : ∀ w ∈ used, PermW 7 w)
    (own : Own enc ci nxt prev last used)
    (fresh : ∀ w ∈ used, ¬ w ~r v)
    (link : PS.LinkK 7 0 last v)
    (len : R.length ≤ 5)
    (clear : 0 = 0 → prev ≤ 4 → prev = 0 ∨ R.length = 3 → ¬ last ~r back v)
    (shift : js = true → R ≠ [] → ¬ v ~r K16.tau2 7 last)
    (allow : m / 2^R.length % 2 = 1) :
    Admits (fullEnds ci nxt s3 (starts key nxt s4 0))
      (Hinge.ready ci nxt s3 (starts key nxt s4 0) 0 (enc last) prev)
      (row ci nxt (enc v)) js prev 0 m R.length := by
  by_cases z : prev = 0
  · subst prev
    obtain ⟨g,mem,a,holds,eq,bit⟩ :=
      Hinge.included E hlast hv hu own fresh link (by decide) len clear shift allow
    simp only [Hinge.ready,beq_self_eq_true,ite_true,Hinge.plain] at mem
    obtain ⟨d,h,rfl⟩ := List.mem_map.mp mem
    exact ⟨_,List.mem_map_of_mem h,a,holds,eq,bit⟩
  let a : Arc := ⟨row ci nxt (enc v),ci (enc v) == ci (nxt (enc last)),
    ci (enc last) == (shape ci nxt (enc v)).c5⟩
  have listed : a ∈ moves ci nxt s3 (enc last) :=
    List.mem_map_of_mem (E.s3_mem last v hlast hv (link.1 rfl))
  obtain ⟨g,memb,hg⟩ := Hinge.member (fullEnds ci nxt s3 (starts key nxt s4 0)) listed
  refine ⟨g,?_,a,hg,rfl,?_⟩
  · simpa only [Hinge.ready,beq_iff_eq,z,ite_false,ite_true] using memb
  exact right_bit E hlast hv len clear (K16.jsM_bit E (by decide) hlast hv allow shift)

theorem admit_sweep (E : Enc 7 enc ci nxt s3 s4 jl st)
    (ok : Orderly fn) (agree : Agrees p wide fn) {gs : List Group}
    (mem : Admits p gs (row ci nxt (enc v)) js prev e m R.length)
    (len : R.length ≤ 5)
    (perm : ∀ w ∈ v::R, PermW 7 w) (door : (v::R).IsChain (DoorEq 7))
    (words : ∀ u ∈ used, PermW 7 u)
    (fresh : ∀ u ∈ used, ∀ w ∈ v::R, ¬ u ~r w) (pw : (v::R).Pairwise (fun a b => ¬ a ~r b))
    (fin : ∀ t z Z, Visible enc ci Z t z (used ++ v::R) →
      (fn (5-R.length) (enc ((v::R).getLast (List.cons_ne_nil _ _))) t z Z).size = 0)
    (viz : Visible enc ci B top occ used) :
    (Hinge.sweep js wide prev e m top occ fn gs B).size = 0 := by
  obtain ⟨g,mg,a,owns,eq,bit⟩ := mem
  apply Hinge.sweep_found (more:=v::R) ok agree mg owns _ viz
  rw [eq]
  exact Hinge.grant E ok len bit perm door words fresh pw fin

theorem paid_sweep (E : Enc 7 enc ci nxt s3 s4 jl st)
    (ok : Orderly fn) (agree : Agrees p wide fn) {arcs : Pack}
    (mem : Admits p arcs.any (row ci nxt (enc v)) js prev 1 m R.length ∨
      Admits p arcs.short (row ci nxt (enc v)) js prev 1 (m &&& 23) R.length)
    (len : R.length ≤ 5)
    (perm : ∀ w ∈ v::R, PermW 7 w) (door : (v::R).IsChain (DoorEq 7))
    (words : ∀ u ∈ used, PermW 7 u)
    (fresh : ∀ u ∈ used, ∀ w ∈ v::R, ¬ u ~r w) (pw : (v::R).Pairwise (fun a b => ¬ a ~r b))
    (fin : ∀ t z Z, Visible enc ci Z t z (used ++ v::R) →
      (fn (5-R.length) (enc ((v::R).getLast (List.cons_ne_nil _ _))) t z Z).size = 0)
    (viz : Visible enc ci B top occ used) :
    (paid js wide prev m top occ fn arcs B).size = 0 := by
  unfold paid
  dsimp only
  rcases mem with a|b
  · have done := admit_sweep E ok agree a len perm door words fresh pw fin viz
    rw [ite_eq_left (beq_iff_eq.mpr done)]
    exact done
  have use : ((m &&& 23) != 0) = true := by
    apply bne_iff_ne.mpr
    intro vanish
    obtain ⟨g,_,x,_,_,bit⟩ := b
    simp [mask,vanish] at bit
  rw [ite_eq_left use]
  split
  · exact beq_iff_eq.mp (by assumption)
  exact admit_sweep E ok agree b len perm door words fresh pw fin (viz.sub (sweep_returns ok))

end SuperpermLowerBounds.Seven.Ports.Braid
