import Sharp.Family

/-! The construction below specializes the contour argument of
L-0045, Arrow.Source.construct_program (Jay Pantone, revision 9259a3cb).
Use exactly M copies of the natural visit order, one unshifted background
and the exact count from NormalExactCount. -/

open CoefficientTwoPrecision
open PositiveParking LiteralState StationaryCircle StationaryUpdate LiteralSchedule PositiveSchedule
open TargetTrace ClosedTrace FiniteRoles BatchSafety RobustMatching NormalContour
open SourceAlphabet SourceFamilyAdapter SourceAdvancement SourceUniverse
open SuperpermutationUpperBound
open Finset

namespace TwoErasures

variable {M k R : ℕ}

theorem ordered_word (hM : 0 < M) (hk : 0 < k) :
    (repeatWord M (List.finRange k)).getLast? = some (⟨k-1,by omega⟩ : Fin k) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  rw [Nat.succ_eq_add_one,repeatWord_add,show repeatWord 1 (List.finRange k)=List.finRange k by simp [repeatWord],
    List.getLast?_append,FiniteProgram.finRange_last k hk]
  rfl

theorem Shape.admissible {q : Fin k → ℕ} (a : Shape M k R q) (hk : 0 < k) :
    Wide (fun i => cutValue (a.slots i)) := by
  cases k
  · omega
  exact a.wide

structure Site (M k : ℕ) (controls old : List ℕ) where
  oldpos : 0 < old.length
  nodup : (controls ++ old).Nodup
  fresh : 9 ∉ controls ++ old
  bg : Fin M → ℕ
  emb : Role k → ℕ
  bi : Function.Injective bg
  ei : Function.Injective emb
  ne : ∀ c i, emb c ≠ bg i
  support : ∀ a, a ∈ controls ++ old ↔ (∃ i, bg i=a) ∨ ∃ c, emb c=a
  controls_mem : ∀ c, emb c ∈ controls
  proj : CyclicEq old (((List.finRange M).map bg).filter (fun a => decide (a ∉ controls)))

variable {controls old : List ℕ}

noncomputable def Site.test (d : Site M k controls old) (a : ℕ) : Bool :=
  decide (∃ i, d.bg i=a)

theorem Site.bt (d : Site M k controls old) (i) : d.test (d.bg i)=true := by
  exact decide_eq_true (show ∃ j, d.bg j=d.bg i from ⟨i,rfl⟩)

theorem Site.et (d : Site M k controls old) (c) : d.test (d.emb c)=false := by
  apply decide_eq_false
  rintro ⟨i,e⟩
  exact d.ne c i e.symm

def mass (M k : ℕ) := M*((k-1)*M+k*(k+1)+1)

structure Realizes (d : Site M k controls old) (hM : 0 < M) {q : Fin k → ℕ}
    (a : Shape M k R q) (A : Place k)
    (C : SourceContour (controls ++ old) (M+k-1)) : Prop where
  simple : C.rows.Pairwise (fun first last => ¬first.base.IsRotated last.base)
  inserted : ∀ row ∈ C.rows, InsertionAbove controls old row.base
  length : C.rows.length=mass M k
  charge : (C.rows.map Row.charge).sum=2*M*k
  ports : portGcd C.rows (M+k-1) ≤ k
  locateRow : ∀ row ∈ C.rows, ∃ n < M*k, ∃ g,
    row.base=ActualPrefix.prefixBase hM d.bg d.emb A (repeatWord M (List.finRange k))
      (fun i => a.slots i.rev) n g

theorem program [NeZero M] (d : Site M k controls old) (hk : 4 ≤ k) (hm : 2*k ≤ M)
    (div : k+1 ∣ M) {q : Fin k → ℕ} (a : Shape M k R q) (A : Place k) :
    ∃ C, Realizes d (by omega) a A C := by
  have pos : 0 < M := by omega
  have two : 2 ≤ M := by omega
  have kpos : 0 < k := by omega
  let cuts : Fin k → Fin M := fun i => a.slots i.rev
  let labels := engineLabels d.emb A
  let orders := List.replicate M (List.finRange k)
  let W := repeatWord M (List.finRange k)
  have word : orders.flatten=W := flatten_replicate _ _
  have normal : ∀ b ∈ orders, b.Perm (List.finRange k) := by
    intro b hb
    rw [List.eq_of_mem_replicate hb]
  have cnt : ∀ i, W.count i=M := normal_word_count _ _
  have returns : executeLabels W labels=labels := normal_word_labels M k div labels
  let last : Fin k := ⟨k-1,by omega⟩
  have finish : W.getLast?=some last := ordered_word pos kpos
  have ri : Function.Injective (residents (k:=k) labels) :=
    SourceAlphabet.residents_injective d.emb d.ei A
  have cross : ∀ (j : Fin k) (i : Fin M), residents labels j ≠ d.bg i :=
    SourceAlphabet.residents_disjoint d.bg d.emb d.ne A
  have wide := a.admissible kpos
  have flip : Wide (fun j => cutValue (cuts j)) :=
    wide_reindex Fin.revPerm _ wide
  obtain ⟨gap,sweeps,finalGap,trace,closed,trail⟩ :=
    closed_complete_trace two d.bg labels cuts d.bi ri cross flip orders normal
      (by rw [word]; exact cnt) (by rw [word]; exact returns) last (by rw [word]; exact finish) 9
  have tw := trace
  rw [word] at tw
  let initial := renderedBase d.bg labels cuts gap
  let rows := scheduleRows 9 sweeps initial
  have nd : initial.Nodup := SourceAlphabet.base_nodup d.bg d.emb d.bi d.ei d.ne A cuts gap
  have len : initial.length=M+k+1 := SourceAlphabet.base_length d.bg d.emb d.bi d.ei d.ne A cuts gap
  have stationary : (render d.bg (residents labels) cuts).length=M+k :=
    render_length d.bg (residents labels) cuts d.bi ri cross
  have based : BasedOn (controls++old) 9 rows :=
    SourceAlphabet.schedule_basedOn two _ d.nodup d.fresh d.bg d.emb d.bi d.ei d.ne d.support
      A W cuts gap sweeps finalGap tw
  have back := executeCuts_closed pos W cuts cnt
  have lhs := trace_last_head pos d.bg W labels cuts gap sweeps finalGap tw last finish
  rw [returns,back] at lhs
  have endpoint := trace_endpoint pos d.bg W labels cuts gap sweeps finalGap tw
  have onbase : renderedBase d.bg labels cuts finalGap=renderedBase d.bg labels cuts gap := by
    simpa only [returns,back] using endpoint.symm.trans closed
  have head : ((render d.bg (residents labels) cuts).rotateLeft gap).head?=some (residents labels last) := by
    have tmp := congrArg (fun x : List ℕ => x.dropLast.head?) onbase
    simp only [renderedBase,List.dropLast_concat] at tmp
    exact tmp.symm.trans lhs
  have mono : StrictMono a.slots := fun x y lt => a.mono lt
  have zero : a.slots ⟨0,kpos⟩=0 := Fin.ext (by simp [Shape.slots,a.zero ⟨0,kpos⟩ rfl])
  have start : W=List.finRange k++repeatWord (M-1) (List.finRange k) := by
    change repeatWord M _ = _
    nth_rw 1 [←Nat.sub_add_cancel pos]
    rfl
  obtain ⟨H,mobile,atRow,lenRun,hLen,_,_,short,avg,run⟩ :=
    InitialNormalRun.initial_normal_run two kpos a.slots mono wide zero d.bg labels W _
      start gap sweeps finalGap tw nd len head 9
  have ports : M+k-1+1=M+k := by omega
  have avoids : TraceDisplacement.Avoids (k:=k) labels (d.bg ⟨0,pos⟩) :=
    ⟨d.ne (A none) _,fun j => cross j _⟩
  have gcd : portGcd rows (M+k-1) ≤ k :=
    ActualMonodromy.actual_portGcd_le two kpos (M+k-1) d.bg d.bi ⟨0,pos⟩ W labels cuts
      gap sweeps finalGap tw (by rw [ports]; exact stationary) nd avoids cnt closed 9
  have grid := ConnectorGrid.grid_choice M k lenRun (portGcd rows (M+k-1)) hk hm avg
    (portGcd_pos rows (M+k-1)) gcd
  let C : SourceContour (controls++old) (M+k-1) :=
    SourceContour.of_run _ _ rows trail based H mobile atRow lenRun (lenRun/portGcd rows (M+k-1))
      (by rw [ports]; exact hLen) run grid.1 grid.2.1 (by rw [ports]; exact short.le)
      (by rw [ports]; exact grid.2.2)
  have sz : orders.length=M := List.length_replicate
  have simple : rows.Pairwise (fun i j => ¬i.base.IsRotated j.base) :=
    GlobalSimplicity.scheduleRows_pairwise (by omega) (by omega) d.test d.bg d.emb d.bi d.ei
      d.bt d.et A cuts flip orders normal sz gap sweeps finalGap trace (by rw [word]; exact returns) closed 9
  have info := NormalExactCount.normal_counts two kpos a.slots mono wide zero d.bg M labels
    gap sweeps finalGap tw nd len head 9
  refine ⟨C,simple,?_,info.1,info.2.1,gcd,?_⟩
  · intro row member
    exact SourceAlphabet.schedule_insertion two controls old d.oldpos d.nodup d.bg d.emb
      d.bi d.ei d.ne d.support d.controls_mem d.proj A W cuts gap sweeps finalGap tw row member
  intro row member
  obtain ⟨n,hn,g,e⟩ := ActualPrefix.row_prefixBase pos d.bg d.emb A W cuts gap sweeps finalGap
    tw 9 row member
  rw [show W=repeatWord M _ from rfl, length_repeatWord,List.length_finRange] at hn
  exact ⟨n,hn,g,e⟩
#print axioms TwoErasures.program
end TwoErasures
