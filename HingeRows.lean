import HingeMark

/- Own-class geometry from the Toll proof, repeated here without the paid
   branch or the extra lookup tables. -/
namespace SuperpermLowerBounds.Seven.Ports.Hinge
open Diagram Packed
open PS (TRow Enc)
open S (PermW WLink DoorEq)
open K16 (tau2)
abbrev Tape := List (List ℕ)

variable {enc : List ℕ → ℕ} {ci nxt : ℕ → ℕ}
  {s3 s4 : ℕ → List ℕ} {jl : List ℕ} {st : ℕ}

def labels (ci nxt : ℕ → ℕ) (allSix : Bool) (q : ℕ) : List ℕ :=
  if allSix then
    let r := shape ci nxt q
    [r.c0,r.c1,r.c2,r.c3,r.c4,r.c5]
  else [ci q]

def spells (ci nxt : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,i => ci i :: spells ci nxt n (nxt i)

theorem spells_more {n i c : ℕ} (h : c ∈ spells ci nxt n i) :
    c ∈ spells ci nxt (n+1) i := by
  induction n generalizing i
  · cases h
  rename_i n ih
  rw [spells] at h ⊢
  rcases List.mem_cons.mp h with e|e
  · exact List.mem_cons.mpr (.inl e)
  exact List.mem_cons.mpr (.inr (ih e))

theorem spelling (E : Enc 7 enc ci nxt s3 s4 jl st)
    {v : List ℕ} {R : Tape} (perm : ∀ w ∈ v::R, PermW 7 w)
    (door : List.IsChain (DoorEq 7) (v::R)) :
    spells ci nxt (R.length+1) (enc v) = (v::R).map (fun w => ci (enc w)) := by
  induction R generalizing v
  · rfl
  rename_i w R ih
  have p := List.isChain_cons_cons.mp door
  rw [spells,E.nxt_eq v w (perm v List.mem_cons_self) p.1,List.map_cons]
  exact congrArg (List.cons _) (ih (fun u hu => perm u (List.mem_cons_of_mem _ hu)) p.2)

theorem door_links {v : List ℕ} {R : Tape} (perm : ∀ w ∈ v::R, PermW 7 w)
    (door : List.IsChain (DoorEq 7) (v::R)) : List.IsChain (WLink 7 2) (v::R) := by
  induction R generalizing v
  · exact List.isChain_singleton _
  rename_i w R ih
  have p := List.isChain_cons_cons.mp door
  refine List.isChain_cons_cons.mpr ⟨?_,ih (fun u hu => perm u (List.mem_cons_of_mem _ hu)) p.2⟩
  have hw : w = tau2 7 v := p.1
  rw [hw]
  exact K16.wlink2_tau2 (by decide) (perm v List.mem_cons_self).2.1

def Own (enc : List ℕ → ℕ) (ci nxt : ℕ → ℕ) (prev : ℕ) (last : List ℕ)
    (used : Tape) : Prop :=
  ∀ c ∈ labels ci nxt (prev == 0) (enc last), ∃ w ∈ used, c = ci (enc w)

theorem target_labels (E : Enc 7 enc ci nxt s3 s4 jl st)
    {v : List ℕ} {R : Tape} (perm : ∀ w ∈ v::R, PermW 7 w)
    (door : List.IsChain (DoorEq 7) (v::R)) {allSix : Bool}
    (six : allSix = true → R.length = 5) {c : ℕ}
    (hc : c ∈ labels ci nxt allSix (enc v)) : ∃ w ∈ v::R, c = ci (enc w) := by
  cases allSix
  · exact ⟨v,List.mem_cons_self,List.mem_singleton.mp hc⟩
  have e := spelling E perm door
  rw [six rfl] at e
  change c ∈ spells ci nxt 6 (enc v) at hc
  rw [e] at hc
  obtain ⟨w,hw,g⟩ := List.mem_map.mp hc
  exact ⟨w,hw,g.symm⟩

theorem row_owns (E : Enc 7 enc ci nxt s3 s4 jl st)
    {v : List ℕ} {R used : Tape} (perm : ∀ w ∈ v::R, PermW 7 w)
    (door : List.IsChain (DoorEq 7) (v::R))
    (pw : List.Pairwise (fun a b => ¬ a ~r b) (v::R))
    (len : R.length ≤ 5) (incl : ∀ w ∈ v::R, w ∈ used) :
    Own enc ci nxt (7-2-R.length) ((v::R).getLast (List.cons_ne_nil _ _)) used := by
  let ne := List.cons_ne_nil v R
  let last := (v::R).getLast ne
  have hl : last ∈ used := incl _ (List.getLast_mem ne)
  intro x hx
  by_cases a : 7-2-R.length = 0
  · have l : R.length = 5 := by omega
    have d : tau2 7 last = v := K16.tau2_getLast_row (by decide) ne perm
      (door_links perm door) pw (by simp [l])
    have e : nxt (enc last) = enc v := E.nxt_eq last v (perm last (List.getLast_mem ne)) d.symm
    rw [a] at hx
    change x ∈ ci (enc last) :: spells ci nxt 5 (nxt (enc last)) at hx
    rcases List.mem_cons.mp hx with g|g
    · exact ⟨last,hl,g⟩
    rw [e] at g
    have m : x ∈ labels ci nxt true (enc v) := by
      change x ∈ spells ci nxt 6 (enc v)
      exact spells_more g
    obtain ⟨w,hw,hc⟩ := target_labels E perm door (fun _ => l) m
    exact ⟨w,incl w hw,hc⟩
  simp only [labels,beq_iff_eq,a,↓reduceIte,List.mem_singleton] at hx
  exact ⟨last,hl,hx⟩


def Holds (p : Posts) (a : Arc) : Group → Prop
  | .one x => a = x
  | .two x y => same p x y = true ∧ (a = x ∨ a = y)

theorem member {a : Arc} {as : List Arc} (p : Posts) (h : a ∈ as) :
    ∃ g ∈ groups p as, Holds p a g := by
  induction as using groups.induct p with
  | case1 => cases h
  | case2 x => exact ⟨_,List.mem_cons_self,List.mem_singleton.mp h⟩
  | case3 x y xs ok ih =>
      rw [groups,ite_eq_left ok]
      rcases List.mem_cons.mp h with e|e
      · exact ⟨_,List.mem_cons_self,ok,.inl e⟩
      rcases List.mem_cons.mp e with f|f
      · exact ⟨_,List.mem_cons_self,ok,.inr f⟩
      obtain ⟨g,hg,t⟩ := ih f
      exact ⟨g,List.mem_cons_of_mem _ hg,t⟩
  | case4 x y xs no ih =>
      rw [groups,ite_eq_right no]
      rcases List.mem_cons.mp h with e|e
      · exact ⟨_,List.mem_cons_self,e⟩
      rcases List.mem_cons.mp e with f|f
      · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,f⟩
      obtain ⟨g,hg,t⟩ := ih f
      exact ⟨g,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg),t⟩

theorem included (E : Enc 7 enc ci nxt s3 s4 jl st)
    {v last : List ℕ} {used : Words} {R : Words} {e prev m : ℕ} {js : Bool}
    (hlast : PermW 7 last) (hv : PermW 7 v)
    (hu : ∀ w ∈ used, PermW 7 w)
    (own : Own enc ci nxt prev last used)
    (fresh : ∀ w ∈ used, ¬ w ~r v)
    (link : PS.LinkK 7 e last v)
    (tag : e ≤ 1) (len : R.length ≤ 5)
    (clear : e = 0 → prev ≤ 4 → prev = 0 ∨ R.length = 3 → ¬ last ~r back v)
    (shift : js = true → R ≠ [] → ¬ v ~r tau2 7 last)
    (allow : m / 2^R.length % 2 = 1) :
    ∃ g ∈ ready ci nxt s3 s4 e (enc last) prev, ∃ a : Arc,
      Holds (fullEnds ci nxt s3 s4) a g ∧ a.row = row ci nxt (enc v) ∧
      mask a js prev e m / 2^R.length % 2 = 1 := by
  have found : enc v ∈ (if e == 0 then s3 else s4) (enc last) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp tag with a|a
    · simpa only [a,beq_self_eq_true,ite_true] using E.s3_mem last v hlast hv (link.1 a)
    simpa only [a,beq_iff_eq,one_ne_zero,↓reduceIte] using E.s4_mem last v hlast hv (link.2 a)
  unfold ready
  split
  · rename_i h
    have zero := beq_iff_eq.mp h
    have mem : enc v ∈ (if e == 0 then (fullEnds ci nxt s3 s4 (enc last)).1
          else (fullEnds ci nxt s3 s4 (enc last)).2) := by
      split
      · rename_i u
        rw [ite_eq_left u] at found
        refine List.mem_filter.mpr ⟨found,?_⟩
        simp only [Bool.and_eq_true,bne_iff_ne]
        refine ⟨?_,?_⟩
        · have deny : ∀ b : Bool, (b = true → False) → (!b) = true := by
            intro b; cases b <;> simp
          apply deny
          intro c
          obtain ⟨w,hw,q⟩ := own (ci (enc v)) (by
            rw [zero]; exact List.contains_iff_mem.mp c)
          exact fresh w hw (E.ci_inj _ _ (hu _ hw) hv q.symm)
        intro c
        obtain ⟨hb,q⟩ := enc_back E hv
        exact clear (beq_iff_eq.mp u) (by omega) (.inl zero) (E.ci_inj _ _ hlast hb
          (c.trans (congrArg ci q)))
      rename_i u
      rw [ite_eq_right u] at found
      exact found
    let x : Arc := ⟨row ci nxt (enc v),false,false⟩
    refine ⟨.one x,List.mem_map_of_mem mem,x,rfl,rfl,?_⟩
    simpa [mask,x] using allow
  let a : Arc := ⟨row ci nxt (enc v),ci (enc v) == ci (nxt (enc last)),
    ci (enc last) == (shape ci nxt (enc v)).c5⟩
  have listed : a ∈ moves ci nxt (if e == 0 then s3 else s4) (enc last) :=
    List.mem_map_of_mem found
  obtain ⟨g,memb,hg⟩ := member (fullEnds ci nxt s3 s4) listed
  refine ⟨g,memb,a,hg,rfl,?_⟩
  exact right_bit E hlast hv len clear (K16.jsM_bit E (by decide) hlast hv allow shift)

end SuperpermLowerBounds.Seven.Ports.Hinge
