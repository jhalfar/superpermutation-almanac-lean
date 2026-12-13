import Sharp.VT

open Finset
namespace TwoErasures
namespace Deletion

theorem common_cell (x y : ℕ) : ∃ j : ℕ, x/2^j=y/2^j := by
  have b : x+y<2^(x+y) := Nat.lt_two_pow_self
  exact ⟨x+y,by rw [Nat.div_eq_of_lt (by omega : x<2^(x+y)), Nat.div_eq_of_lt (by omega : y<2^(x+y))]⟩

def level (x y : ℕ) := Nat.find (common_cell x y)

variable {x y z j w a b : ℕ}

theorem cell_iff : level x y ≤ j ↔ x/2^j=y/2^j := by
  refine ⟨fun h => ?_, Nat.find_min' (common_cell x y)⟩
  obtain ⟨u,eu⟩ := Nat.pow_dvd_pow 2 h
  have e : x / 2^level x y = y / 2^level x y := Nat.find_spec (common_cell x y)
  rw [eu,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,e]

theorem level_self (x) : level x x = 0 := by
  exact Nat.eq_zero_of_le_zero (cell_iff.mpr rfl)

theorem level_le (h : x<2^w) (i : y<2^w) : level x y ≤ w := by
  exact cell_iff.mpr ((Nat.div_eq_of_lt h).trans (Nat.div_eq_of_lt i).symm)

theorem level_max (lo : x≤y) (hi : y≤z) :
    level x z = max (level x y) (level y z) := by
  apply Nat.le_antisymm
  · exact cell_iff.mpr ((cell_iff.mp (le_max_left _ _)).trans (cell_iff.mp (le_max_right _ _)))
  · have e := cell_iff.mp (le_refl (level x z))
    have A := Nat.div_le_div_right (c:=2^level x z) lo
    have B := Nat.div_le_div_right (c:=2^level x z) hi
    exact max_le (cell_iff.mpr (by omega)) (cell_iff.mpr (by omega))

theorem level_split (h : x<y) : ∃ j, level x y=j+1 := by
  have e : 0<level x y := Nat.pos_of_ne_zero (fun eq => h.ne (by simpa using cell_iff.mp eq.le))
  exact ⟨level x y - 1,by omega⟩

theorem level_at (e : level x y=j+1) :
    x/2^j ≠ y/2^j ∧ x/2^j/2=y/2^j/2 := by
  have h := cell_iff.mp e.le
  rw [pow_succ,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul] at h
  exact ⟨fun q => (Nat.not_succ_le_self j) (e.ge.trans (cell_iff.mpr q)),h⟩

def Close (x y : ℕ) := x≤y+2 ∧ y≤x+2

def Secure (x y : ℕ) := ∀ j, level x y=j+1 →
    (∀ a, Close x a → a/2^j=x/2^j) ∧ (∀ b, Close y b → b/2^j=y/2^j)

theorem level_preserved (lt : x<y) (safe : Secure x y) (p : Close x a) (q : Close y b) :
    level x y=level a b := by
  obtain ⟨i,e⟩ := level_split lt
  obtain ⟨g,u⟩ := level_at e
  have l := (safe i e).1 a p
  have r := (safe i e).2 b q
  have low : ¬ level a b ≤ i := fun le => g (l.symm.trans ((cell_iff.mp le).trans r))
  have high : level a b ≤ i+1 := by
    apply cell_iff.mpr
    rw [pow_succ,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,l,r,u]
  omega

theorem stagger_impossible (lt : x<y) (lt' : a<b)
    (safe : Secure x y) (eq : level x y=level a b) (near : Close y a) : False := by
  obtain ⟨i,e⟩ := level_split lt
  have l := level_at e
  have r := level_at (eq.symm.trans e)
  have g := (safe i e).2 a near
  have u := Nat.div_le_div_right (c:=2^i) lt.le
  have v := Nat.div_le_div_right (c:=2^i) lt'.le
  omega

def Pair (a b : ℕ) := a<b ∧ Secure a b

def Clean (x : List ℕ) := x.Pairwise Pair

theorem clean_cons {i : ℕ} {l} : Clean (i::l) ↔ (∀ j∈l, Pair i j) ∧ Clean l :=
  List.pairwise_cons

theorem adj_bound {l : List ℕ} (h : Limited (2^w) l) : Limited (w+1) (adj level l) := by
  induction l
  · simp [Limited,adj]
  rename_i a t ih
  cases t
  · simp [Limited,adj]
  rename_i b m
  intro i hi
  simp only [adj,List.mem_cons] at hi
  rcases hi with e|e
  · exact e.symm ▸ Nat.lt_succ_of_le (level_le (h a (by simp)) (h b (by simp)))
  · exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) i e

theorem adj_stable {l r : List ℕ} (h : Clean l) (e : List.Forall₂ Close l r) :
    adj level l=adj level r := by
  induction e
  · rfl
  rename_i i j l r c f ih
  have clean := clean_cons.mp h
  have w := ih clean.2
  cases f
  · rfl
  rename_i a b l r d f
  have p := clean.1 a (by simp)
  simp only [adj,level_preserved p.1 p.2 c d,w]

variable {l r : List ℕ} {i : ℕ}

theorem lost_erase (h : i<l.length) : Lost l (l.eraseIdx i) := by
  induction l generalizing i
  · simp at h
  rename_i a t ih
  cases i
  · exact ⟨[],t,a,rfl,rfl⟩
  · rename_i j
    exact (ih (i:=j) (by simpa using h)).cons a

theorem adj_erase (h : Clean l) (large : 2≤l.length) (li : i<l.length) :
    Lost (adj level l) (adj level (l.eraseIdx i)) := by
  have e := lost_erase li
  have ne : 0<(l.eraseIdx i).length := by rw [List.length_eraseIdx_of_lt li]; omega
  generalize l.eraseIdx i = z at e ne ⊢
  obtain ⟨u,t,a,rfl,rfl⟩ := e
  apply adj_lost level _ _ _ ne
  obtain ⟨_,q,s⟩ := List.pairwise_append.mp h
  intro b hb c hc
  have left := (s b hb a (by simp)).1
  have right := ((List.pairwise_cons.mp q).1 c hc).1
  rw [level_max left.le right.le]
  exact max_choice _ _

theorem no_shift (cl : Clean l) (cr : Clean r)
    (li : 1<l.length) (lj : 1<r.length)
    (e : adj level l=adj level r)
    (near : List.Forall₂ Close (l.eraseIdx 0) (r.eraseIdx (j+1))) : False := by
  cases l
  · simp at li
  rename_i x xs
  cases xs
  · simp at li
  rename_i y u
  cases r
  · simp at lj
  rename_i a rs
  cases rs
  · simp at lj
  rename_i b v
  have p := (clean_cons.mp cl).1 y (by simp)
  have q := (clean_cons.mp cr).1 b (by simp)
  simp only [adj,List.cons.injEq] at e
  exact stagger_impossible p.1 q.1 p.2 e.1 (List.forall₂_cons.mp near).1

theorem align (cl : Clean l) (cr : Clean r) (len : l.length=r.length)
    (li : i<l.length) (lj : j<r.length)
    (e : adj level l=adj level r)
    (near : List.Forall₂ Close (l.eraseIdx i) (r.eraseIdx j)) : i=j := by
  induction l generalizing i j r
  · simp at li
  rename_i x l ih
  cases r
  · simp at lj
  rename_i a r
  rcases i with _|i <;> rcases j with _|j
  · rfl
  · exact False.elim (no_shift cl cr (by omega) (by omega) e near)
  · have rev : List.Forall₂ Close ((a::r).eraseIdx 0) ((x::l).eraseIdx (i+1)) :=
      List.Forall₂.flip (near.imp (fun _ _ h => ⟨h.2,h.1⟩))
    exact False.elim (no_shift cr cl (by omega) (by omega) e.symm rev)
  · have hl := (clean_cons.mp cl).2
    have hr := (clean_cons.mp cr).2
    have et := congrArg List.tail e
    rw [adj_cons_tail,adj_cons_tail] at et
    exact congrArg Nat.succ (ih hl hr (by simpa using len) (by simpa using li)
      (by simpa using lj) et (List.forall₂_cons.mp near).2)

abbrev Summary (n w : ℕ) := ZMod (w+1) × ZMod 2 × ZMod n

def locator (n w : ℕ) (l : List ℕ) : Summary n w := sig n (w+1) (adj level l)

theorem locate {n : ℕ} (cl : Clean l) (cr : Clean r)
    (bl : Limited (2^w) l) (br : Limited (2^w) r)
    (len : l.length=r.length) (size : l.length≤n)
    (li : i<l.length) (lj : j<r.length)
    (color : locator n w l=locator n w r)
    (near : List.Forall₂ Close (l.eraseIdx i) (r.eraseIdx j)) : i=j := by
  by_cases large : 2≤l.length
  · have lost := adj_erase cl large li
    have alt := adj_erase cr (by omega) lj
    have stable := adj_stable (List.Pairwise.sublist (l.eraseIdx_sublist i) cl) near
    rw [←stable] at alt
    have sz : (adj level (l.eraseIdx i)).length<n := by
      rw [adj_length,List.length_eraseIdx_of_lt li]
      omega
    exact align cl cr len li lj (vt lost alt sz (adj_bound bl) (adj_bound br) color) near
  · omega

theorem summary_card (n w : ℕ) [NeZero n] : Fintype.card (Summary n w)=(w+1)*(2*n) := by
  simp [Summary,ZMod.card]
#print axioms TwoErasures.Deletion.locate
end Deletion
end TwoErasures
