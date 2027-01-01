import Model
import Whole

/-! What a good state says about real chains. -/
namespace N7
open SuperpermLowerBounds Hunter PreimageChain IntervalBound
set_option linter.deprecated false

/-- A reading direction. -/
structure Dir where
  N : Net
  ents : R → List (Vtx 7)
  first : R → Vtx 7
  last : R → Vtx 7
  link : R → R → Prop
  len_ok : ∀ x, (ents x).length = x.len
  mem_ok : ∀ x v, v ∈ ents x ↔ v ∈ x.entries
  bl_ok : ∀ x, x.len ≤ 6 → ∀ i (h : i < (ents x).length), N.bl (ix (first x)) i = cl (ents x)[i]
  ls_ok : ∀ x, 1 ≤ x.len → x.len ≤ 6 → N.ls (ix (first x)) (x.len-1) = ix (last x)
  sc_ok : ∀ x y, link x y → apart (last x) (first y) → ∃ j < 5, N.sc (ix (last x)) j = ix (first y)
  perm : ∀ x, (ents x).Perm x.entries
  first_mem : ∀ x, 1 ≤ x.len → first x ∈ x.entries
  last_mem : ∀ x, 1 ≤ x.len → last x ∈ x.entries

theorem entry_at (x : R) {i : Nat} (h : i < x.entries.length) : x.entries[i] = tau2V^[i] x.entry := by
  simp [NRow.entries]

noncomputable def fwd : Dir where
  N := NF
  ents := NRow.entries
  first := NRow.entry
  last := NRow.lastEntry
  link x y := edge x y = 3
  len_ok x := by simp [NRow.entries]
  mem_ok _ _ := Iff.rfl
  bl_ok x sz i h := by
    have hi : i < x.len := by simpa [NRow.entries] using h
    rw [blF _ (by omega), entry_at]
  ls_ok x lo sz := by rw [lsF _ (by omega)]; rfl
  sc_ok _ _ h a := scF h a
  perm _ := List.Perm.refl _
  first_mem x h := x.entry_mem h
  last_mem x h := x.lastEntry_mem h

theorem last_iter (x : R) {i : Nat} (h : i < x.len) : tau2V^[i] (tau2V^[x.len-1-i] x.entry) = x.lastEntry := by
  rw [← Function.iterate_add_apply]
  unfold NRow.lastEntry
  congr 1
  omega

noncomputable def bwd : Dir where
  N := NB
  ents x := x.entries.reverse
  first := NRow.lastEntry
  last := NRow.entry
  link x y := edge y x = 3
  len_ok x := by simp [NRow.entries]
  mem_ok _ _ := List.mem_reverse
  bl_ok x sz i h := by
    have hi : i < x.len := by simpa [NRow.entries] using h
    have e := lsB (tau2V^[x.len-1-i] x.entry) (i := i) (by omega)
    rw [last_iter x hi] at e
    rw [blB _ (ix_lt _) (by omega), e, List.getElem_reverse, entry_at]
    have : x.entries.length = x.len := by simp [NRow.entries]
    rw [this]
    rfl
  ls_ok x lo sz := by
    have e := lsB (tau2V^[x.len-1-(x.len-1)] x.entry) (i := x.len-1) (by omega)
    rw [last_iter x (by omega)] at e
    rw [e, Nat.sub_self]; rfl
  sc_ok x y h a := scB h (fun k => a k.symm)
  perm _ := List.reverse_perm _
  first_mem x h := x.lastEntry_mem h
  last_mem x h := x.entry_mem h

/-- `L` can follow the row `x`. -/
def Follows (d : Dir) : R → List R → Prop
  | _,[] => True
  | x,y::t => d.link x y ∧ Follows d y t

/-- gain of a block -/
noncomputable def gn (PR : Nat) (v : Vtx 7) : Int := (pr PR (cl v) : Int)
/-- Priced score of a row. -/
noncomputable def score (PR kap : Nat) (x : R) : Int := -(kap:Int) + (x.entries.map (gn PR)).sum
noncomputable def total' (f : R → Int) (L : List R) : Int := (L.map f).sum

/-- A chain of rows that uses only free blocks, each at most once, and none of `O`. -/
structure Loose (U : Nat) (O : Vtx 7 → Prop) (L : List R) : Prop where
  lens : ∀ x ∈ L, 1 ≤ x.len ∧ x.len ≤ 6
  free : ∀ x ∈ L, ∀ a ∈ x.entries, U.testBit (cl a) = false
  away : ∀ x ∈ L, ∀ a ∈ x.entries, ∀ o, O o → apart o a
  pw : (rowsEntries L).Pairwise apart

theorem Loose.tail {U : Nat} {O : Vtx 7 → Prop} {x : R} {t : List R} (h : Loose U O (x::t)) :
    Loose U (fun o => o ∈ x.entries ∨ O o) t := by
  have pw := h.pw
  have e : rowsEntries (x::t) = x.entries ++ rowsEntries t := by simp [rowsEntries]
  rw [e, List.pairwise_append] at pw
  refine ⟨fun y hy => h.lens y (by simp [hy]), fun y hy => h.free y (by simp [hy]), ?_, pw.2.1⟩
  rintro y hy a ha o (ho|ho)
  · exact pw.2.2 o ho a (List.mem_flatMap.mpr ⟨y,hy,ha⟩)
  · exact h.away y (by simp [hy]) a ha o ho

/-- the state's used blocks: those of `U` and those of `O` -/
def Rep (U used : Nat) (O : Vtx 7 → Prop) : Prop :=
  ∀ v : Vtx 7, used.testBit (cl v) = true → U.testBit (cl v) = true ∨ ∃ o, O o ∧ ¬ apart o v

theorem ps_sum (PR : Nat) (bl : Nat → Nat) (l : List (Vtx 7)) (e : Nat) (he : l.length = e+1)
    (h : ∀ i (hi : i < l.length), bl i = cl l[i]) : (ps PR bl e : Int) = (l.map (gn PR)).sum := by
  induction e generalizing l with
  | zero =>
    match l, he with
    | [a], _ => have := h 0 (by simp); simp [ps, gn, this]
  | succ e ih =>
    obtain ⟨m,a,rfl⟩ : ∃ m a, l = m ++ [a] := ⟨_,_,(List.dropLast_append_getLast (by intro z; subst z; simp at he)).symm⟩
    have lm : m.length = e+1 := by simpa using he
    have := ih m lm (fun i hi => by
      have := h i (by simp; omega)
      rw [this, List.getElem_append_left hi])
    have la := h (e+1) (by simp; omega)
    rw [List.getElem_append_right (by omega)] at la
    simp only [lm, Nat.sub_self, List.getElem_cons_zero] at la
    rw [ps, la]
    push_cast
    rw [this]
    simp [gn]

theorem row_ps {d : Dir} (PR : Nat) {x : R} (lo : 1 ≤ x.len) (hi : x.len ≤ 6) :
    (ps PR (d.N.bl (ix (d.first x))) (x.len-1) : Int) = (x.entries.map (gn PR)).sum := by
  rw [ps_sum PR _ (d.ents x) (x.len-1) (by rw [d.len_ok]; omega) (fun i h => d.bl_ok x hi i h)]
  exact ((d.perm x).map _).sum_eq

theorem row_bit {d : Dir} {x : R} (lo : 1 ≤ x.len) (hi : x.len ≤ 6) (j : Nat) :
    (mk (d.N.bl (ix (d.first x))) (x.len-1)).testBit j = true ↔ ∃ a ∈ x.entries, cl a = j := by
  rw [mk_bit]
  constructor
  · rintro ⟨i,h,e⟩
    have hl : i < (d.ents x).length := by rw [d.len_ok]; omega
    rw [d.bl_ok x hi i hl] at e
    exact ⟨_,(d.mem_ok x _).mp (List.getElem_mem hl),e⟩
  · rintro ⟨a,ha,e⟩
    obtain ⟨i,hl,r⟩ := List.mem_iff_getElem.mp ((d.mem_ok x a).mpr ha)
    refine ⟨i,by rw [d.len_ok] at hl; omega,?_⟩
    rw [d.bl_ok x hi i hl, r, e]

/-- the counter allows the rows of `L`, and its end counts -/
def Uok (r : Rule) : Nat → List R → Prop
  | u,[] => r.fl u = true
  | u,y::t => r.al u (y.len-1) = true ∧ Uok r (u + r.a (y.len-1) - r.d (y.len-1)) t

theorem next_apart {d : Dir} {x y : R} {t : List R} {U : Nat} {O : Vtx 7 → Prop} (lx : 1 ≤ x.len)
    (h : Loose U (fun o => o ∈ x.entries ∨ O o) (y::t)) : apart (d.last x) (d.first y) :=
  h.away y (by simp) _ (d.first_mem y (h.lens y (by simp)).1) _ (Or.inl (d.last_mem x lx))

theorem walk {d : Dir} {r : Rule} {U : Nat} (hG : r.G ≤ 4000) (L : List R) {x : R} {s : State} {O : Vtx 7 → Prop} (lx : 1 ≤ x.len)
    (good : Good d.N r s) (hy : s.y = ix (d.last x)) (rep : Rep U s.used (fun o => o ∈ x.entries ∨ O o))
    (h : Loose U (fun o => o ∈ x.entries ∨ O o) L) (fo : Follows d x L) (uok : Uok r s.u L)
    (H : ∀ a b, L = a ++ b → a ≠ [] → 0 < (s.z:Int) + total' (score r.PR r.kap) a ∨ total' (score r.PR r.kap) b ≤ r.G)
    (Hz : (∀ u, r.fl u = true) ∨ ∀ a b, L = a ++ b → (s.z:Int) + total' (score r.PR r.kap) a ≤ 8191) :
    (s.z:Int) + total' (score r.PR r.kap) L ≤ r.G := by
  induction L generalizing x s O with
  | nil =>
    obtain ⟨_,here,_⟩ := good
    have := here uok
    simp only [total', List.map_nil, List.sum_nil]
    omega
  | cons y t ih =>
    obtain ⟨_,here,next⟩ := good
    obtain ⟨j,hj,e⟩ := d.sc_ok x y fo.1 (next_apart lx h)
    have sz := h.lens y (by simp)
    have p := row_ps (d := d) r.PR sz.1 sz.2
    have b := row_bit (d := d) sz.1 sz.2
    rw [← hy] at e
    rw [← e] at p b
    have cons : total' (score r.PR r.kap) (y::t) = score r.PR r.kap y + total' (score r.PR r.kap) t := by simp [total']
    have sy : score r.PR r.kap y = -(r.kap:Int) + (ps r.PR (d.N.bl (d.N.sc s.y j)) (y.len-1) : Int) := by rw [p, score]
    have one : total' (score r.PR r.kap) [y] = score r.PR r.kap y := by simp [total']
    by_cases big : r.kap < s.z + ps r.PR (d.N.bl (d.N.sc s.y j)) (y.len-1)
    · have free : s.used &&& mk (d.N.bl (d.N.sc s.y j)) (y.len-1) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and, Nat.zero_testBit]
        by_contra no
        simp only [Bool.not_eq_false, Bool.and_eq_true] at no
        obtain ⟨a,ha,q⟩ := (b i).mp no.2
        have u := no.1
        rw [← q] at u
        rcases rep a u with g|⟨o,ho,k⟩
        · rw [h.free y (by simp) a ha] at g; contradiction
        · exact k (h.away y (by simp) a ha o ho)
      have cap : s.z + ps r.PR (d.N.bl (d.N.sc s.y j)) (y.len-1) ≤ r.kap + 8191 := by
        rcases Hz with f|f
        · have := here (f _)
          have := ps_le r.PR (d.N.bl (d.N.sc s.y j)) (y.len-1)
          omega
        · have := f [y] t rfl
          rw [one, sy] at this
          omega
      have g := next j hj (y.len-1) (by omega) ⟨free,big,cap,uok.1⟩
      have zz : ((nextS d.N r s j (y.len-1)).z : Int) = s.z + score r.PR r.kap y := by
        rw [sy]; unfold nextS; dsimp only; omega
      have := ih (s := nextS d.N r s j (y.len-1)) (x := y) (O := fun o => o ∈ x.entries ∨ O o) sz.1 g
        (by unfold nextS; dsimp only; rw [e]; exact d.ls_ok y sz.1 sz.2)
        (by
          intro v hv
          unfold nextS at hv
          dsimp only at hv
          rw [add_or _ _ free, Nat.testBit_or, Bool.or_eq_true] at hv
          rcases hv with hv|hv
          · rcases rep v hv with q|⟨o,ho,k⟩
            · exact Or.inl q
            · exact Or.inr ⟨o,Or.inr ho,k⟩
          · obtain ⟨a,ha,q⟩ := (b _).mp hv
            exact Or.inr ⟨a,Or.inl ha,fun k => cl_ne k q⟩)
        h.tail fo.2 uok.2
        (by
          intro a b hab ne
          have := H (y::a) b (by rw [hab]; rfl) (by simp)
          have c : total' (score r.PR r.kap) (y::a) = score r.PR r.kap y + total' (score r.PR r.kap) a := by simp [total']
          rw [c] at this
          rw [zz]
          omega)
        (by
          refine Hz.imp id ?_
          intro f a b hab
          have := f (y::a) b (by rw [hab]; rfl)
          have c : total' (score r.PR r.kap) (y::a) = score r.PR r.kap y + total' (score r.PR r.kap) a := by simp [total']
          rw [c] at this
          rw [zz]
          omega)
      rw [zz] at this
      rw [cons]
      omega
    · rcases H [y] t rfl (by simp) with q|q
      · rw [one, sy] at q; omega
      · rw [cons, sy]; omega

end N7
