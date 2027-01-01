import Parts
import Close

/-! What one certificate proves: no counter-example has a chain that starts along its path. -/
namespace N7
open SuperpermLowerBounds Hunter PreimageChain IntervalBound
set_option exponentiation.threshold 40000
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-- the rows `t` after the word `y` are the lanes `p` -/
def Enc : Nat → List Nat → List R → Prop
  | _, [], [] => True
  | y, i::p, x::t => i < 30 ∧ NF.sc y (i/6) = ix x.entry ∧ x.len = i%6+1 ∧ Enc (ix x.lastEntry) p t
  | _, _, _ => False

def row0 : R := ⟨idVtx 7,6⟩

/-- No counter-example has its chief chain along `p` (`M` seams in all, plain block price `b`, number of chains in `Q`). -/
def Dead (M b : Nat) (Q : Nat → Prop) (p : List Nat) : Prop :=
  ∀ K pre s E, Counter M K reps → Q K.length →
    Start K 50 b (720 * b + (6*b-50) * (K.length - M)) pre (row0 :: (s ++ E)) → Enc (NF.ls 0 5) p s → False

noncomputable section
/-- follow the lanes `p`; the blocks met must have price zero; the end must be `U' u' y'` -/
def chkW (b PR U' u' y' : Nat) : List Nat → Nat → Nat → Nat → Bool :=
  @List.rec Nat (fun _ => Nat → Nat → Nat → Bool) (fun U u y => and (Nat.beq U U') (and (Nat.beq u u') (Nat.beq y y')))
    (fun i _ r U u y => and (Nat.ble (Nat.succ i) 30) (ev (Nat.div i 6) fun k => ev (Nat.mod i 6) fun e => ev (NF.sc y k) fun x =>
      and (Nat.beq (ps PR (NF.bl x) e) 0)
        (ev (Nat.add U (mk (NF.bl x) e)) fun U => ev (Nat.sub (Nat.add u 50) (Nat.mul b (Nat.sub 5 e))) fun u => ev (NF.ls x e) fun y => r U u y)))
def chkS (b PR U' u' y' : Nat) (p : List Nat) : Bool :=
  and (Nat.beq (ps PR (NF.bl 0) 5) 0) (ev (mk (NF.bl 0) 5) fun U => ev (NF.ls 0 5) fun y => chkW b PR U' u' y' p U 50 y)

/-- does some path of the list cover every way to go on? -/
def cov (b T : Nat) : Nat → List (List Nat) → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | n+1, L, U, u, y => 
    or (L.any fun l => l.isEmpty) (and (Nat.ble (Nat.succ u) T)
      (all (fun i => ev (Nat.div i 6) fun k => ev (Nat.mod i 6) fun e => ev (NF.sc y k) fun x => ev (mk (NF.bl x) e) fun m =>
        or (Nat.beq (Nat.land U m) 0 |>.not) (or (Nat.ble (Nat.add u 50) (Nat.mul b (Nat.sub 5 e)))
          (cov b T n (L.filterMap fun l => match l with | [] => none | j::t => if Nat.beq i j then some t else none)
            (Nat.add U m) (Nat.sub (Nat.add u 50) (Nat.mul b (Nat.sub 5 e))) (NF.ls x e)))) 30))
end

/-- what is known after the rows `t` -/
structure PInv (b : Nat) (t : List R) (U u y : Nat) : Prop where
  bits : ∀ c, U.testBit c = true ↔ ∃ v ∈ rowsEntries t, cl v = c
  sum : (u:Int) = total' (plain 50 b) t
  last : ∃ s z, t = s ++ [z] ∧ 1 ≤ z.len ∧ y = ix z.lastEntry

theorem entries_cat (A B : List R) : rowsEntries (A ++ B) = rowsEntries A ++ rowsEntries B := by
  simp [rowsEntries]
theorem entries_one (x : R) : rowsEntries [x] = x.entries := by simp [rowsEntries]
theorem total_append (f : R → Int) (A B : List R) : total' f (A ++ B) = total' f A + total' f B := by
  simp [total']
theorem total_one (f : R → Int) (x : R) : total' f [x] = f x := by simp [total']

theorem plain_step (b : Nat) (x : R) (hx : 1 ≤ x.len ∧ x.len ≤ 6) : plain 50 b x = 50 - ((b * (5 - (x.len-1)) : Nat) : Int) := by
  unfold plain
  have : (5 - (x.len-1) : Nat) = 6 - x.len := by omega
  rw [this, Nat.cast_mul, Nat.cast_sub hx.2]
  norm_num

theorem inv_step {b : Nat} {t : List R} {U u y : Nat} (h : PInv b t U u y) {x : R} (hx : 1 ≤ x.len ∧ x.len ≤ 6)
    (pw : (rowsEntries (t ++ [x])).Pairwise apart) (pos : 0 < total' (plain 50 b) (t ++ [x])) :
    U &&& mk (NF.bl (ix x.entry)) (x.len-1) = 0 ∧ b * (5 - (x.len-1)) < u + 50 ∧
    PInv b (t ++ [x]) (U + mk (NF.bl (ix x.entry)) (x.len-1)) (u + 50 - b * (5 - (x.len-1))) (NF.ls (ix x.entry) (x.len-1)) := by
  have rb := row_bit (d := fwd) hx.1 hx.2
  change ∀ j, (mk (NF.bl (ix x.entry)) (x.len-1)).testBit j = true ↔ _ at rb
  rw [entries_cat, entries_one, List.pairwise_append] at pw
  have free : U &&& mk (NF.bl (ix x.entry)) (x.len-1) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_contra no
    simp only [Bool.not_eq_false, Bool.and_eq_true] at no
    obtain ⟨a,ha,e⟩ := (rb i).mp no.2
    obtain ⟨v,hv,f⟩ := (h.bits i).mp no.1
    exact cl_ne (pw.2.2 v hv a ha) (f.trans e.symm)
  rw [total_append, total_one, plain_step b x hx, ← h.sum] at pos
  refine ⟨free, by omega, ?_, ?_, ⟨t,x,rfl,hx.1,?_⟩⟩
  · intro c
    rw [add_or _ _ free, Nat.testBit_or, Bool.or_eq_true, h.bits, rb, entries_cat, entries_one]
    constructor
    · rintro (⟨v,a,e⟩|⟨v,a,e⟩)
      · exact ⟨v,List.mem_append_left _ a,e⟩
      · exact ⟨v,List.mem_append_right _ a,e⟩
    · rintro ⟨v,a,e⟩
      rcases List.mem_append.mp a with a|a
      · exact Or.inl ⟨v,a,e⟩
      · exact Or.inr ⟨v,a,e⟩
  · rw [total_append, total_one, plain_step b x hx, ← h.sum]
    omega
  · exact fwd.ls_ok x hx.1 hx.2

theorem ps_zero {PR : Nat} {x : R} (hx : 1 ≤ x.len ∧ x.len ≤ 6) (h : ps PR (NF.bl (ix x.entry)) (x.len-1) = 0) :
    ∀ v ∈ x.entries, pr PR (cl v) = 0 := by
  have e := row_ps (d := fwd) PR hx.1 hx.2
  change (ps PR (NF.bl (ix x.entry)) (x.len-1) : Int) = _ at e
  rw [h] at e
  intro v hv
  have nn : ∀ w ∈ x.entries.map (gn PR), (0:Int) ≤ w := by
    intro w hw
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hw
    exact Int.natCast_nonneg _
  have := List.single_le_sum nn _ (List.mem_map_of_mem hv)
  rw [← e] at this
  unfold gn at this
  omega

theorem walk_ok {b PR U' u' y' : Nat} (p : List Nat) {t s E : List R} {U u y : Nat} (h : PInv b t U u y)
    (lens : ∀ x ∈ s, 1 ≤ x.len ∧ x.len ≤ 6) (enc : Enc y p s) (pw : (rowsEntries (t ++ s)).Pairwise apart)
    (pos : ∀ a c, s ++ E = a ++ c → a ≠ [] → 0 < total' (plain 50 b) (t ++ a))
    (yes : chkW b PR U' u' y' p U u y = true) : PInv b (t ++ s) U' u' y' ∧ ∀ v ∈ rowsEntries s, pr PR (cl v) = 0 := by
  induction p generalizing t s U u y with
  | nil =>
    cases s with
    | cons x s => exact enc.elim
    | nil =>
      have yes : and (Nat.beq U U') (and (Nat.beq u u') (Nat.beq y y')) = true := yes
      obtain ⟨a,c⟩ := and_t.mp yes
      obtain ⟨c,d⟩ := and_t.mp c
      rw [beq_t.mp a, beq_t.mp c, beq_t.mp d] at h
      exact ⟨by simpa using h, by simp [rowsEntries]⟩
  | cons i p ih =>
    cases s with
    | nil => exact enc.elim
    | cons x s =>
      obtain ⟨hi,e1,e2,rest⟩ := enc
      have yes : and (Nat.ble (Nat.succ i) 30) (ev (Nat.div i 6) fun k => ev (Nat.mod i 6) fun e => ev (NF.sc y k) fun x =>
        and (Nat.beq (ps PR (NF.bl x) e) 0)
        (ev (Nat.add U (mk (NF.bl x) e)) fun U => ev (Nat.sub (Nat.add u 50) (Nat.mul b (Nat.sub 5 e))) fun u => ev (NF.ls x e) fun y =>
          chkW b PR U' u' y' p U u y)) = true := yes
      simp only [ev_eq] at yes
      have yes := (and_t.mp yes).2
      rw [show Nat.div i 6 = i/6 from rfl, e1, show Nat.mod i 6 = x.len - 1 by change i%6 = _; omega] at yes
      obtain ⟨z,yes⟩ := and_t.mp yes
      have hx := lens x (by simp)
      have pw' : (rowsEntries ((t ++ [x]) ++ s)).Pairwise apart := by simpa using pw
      have st := inv_step h hx (by rw [entries_cat] at pw'; exact (List.pairwise_append.mp pw').1) (pos [x] (s ++ E) (by simp) (by simp))
      have ls : NF.ls (ix x.entry) (x.len-1) = ix x.lastEntry := fwd.ls_ok x hx.1 hx.2
      have r := ih (t := t ++ [x]) (s := s) st.2.2 (fun w hw => lens w (by simp [hw])) (by rw [ls]; exact rest) pw'
        (by
          intro a c hac ne
          have := pos (x::a) c (by rw [List.cons_append, hac]; rfl) (by simp)
          simpa using this) yes
      refine ⟨by simpa using r.1, ?_⟩
      intro v hv
      have : v ∈ x.entries ∨ v ∈ rowsEntries s := by simpa [rowsEntries] using hv
      rcases this with a|a
      · exact ps_zero hx (beq_t.mp z) v a
      · exact r.2 v a

theorem ix0 : ix (idVtx 7) = 0 := ix_eq (by decide) (by
  have : Dg 0 = [1,2,3,4,5,6,7] := by unfold Dg; decide +kernel
  rw [this]; decide)

theorem ls_len (x : R) (h : 1 ≤ x.len ∧ x.len ≤ 6) {y n : Nat} (hy : ix x.entry = y) (hn : x.len - 1 = n) :
    NF.ls y n = ix x.lastEntry := by
  rw [← hy, ← hn]; exact fwd.ls_ok x h.1 h.2

theorem inv0 (b : Nat) : PInv b [row0] (mk (NF.bl 0) 5) 50 (NF.ls 0 5) := by
  have rb := row_bit (d := fwd) (x := row0) (by decide) (by decide)
  have rb : ∀ j, (mk (NF.bl 0) 5).testBit j = true ↔ ∃ a ∈ row0.entries, cl a = j := by
    intro j
    exact (iff_of_eq (congrArg (fun q => (mk (NF.bl q) 5).testBit j = true) ix0)).symm.trans (rb j)
  refine ⟨?_,?_,⟨[],row0,rfl,by decide,?_⟩⟩
  · intro c; rw [rb, entries_one]
  · rw [total_one]; simp [plain, row0]
  · exact ls_len row0 (by decide) ix0 rfl

/-- the state at the end of the path of a certificate -/
theorem start_ok {b PR U u y : Nat} {p : List Nat} (yes : chkS b PR U u y p = true) {s E : List R}
    (lens : ∀ x ∈ s, 1 ≤ x.len ∧ x.len ≤ 6) (enc : Enc (NF.ls 0 5) p s) (pw : (rowsEntries (row0 :: s)).Pairwise apart)
    (pos : ∀ a c, row0 :: (s ++ E) = a ++ c → a ≠ [] → 0 < total' (plain 50 b) a) :
    PInv b (row0 :: s) U u y ∧ ∀ v ∈ rowsEntries (row0 :: s), pr PR (cl v) = 0 := by
  unfold chkS at yes
  obtain ⟨a,yes⟩ := and_t.mp yes
  simp only [ev_eq] at yes
  have r := walk_ok (t := [row0]) (s := s) (E := E) p (inv0 b) lens enc pw (by
    intro a c hac ne
    exact pos (row0::a) c (by rw [hac]; rfl) (by simp)) yes
  refine ⟨r.1,?_⟩
  intro v hv
  have : v ∈ row0.entries ∨ v ∈ rowsEntries s := by simpa [rowsEntries] using hv
  rcases this with q|q
  · have a := beq_t.mp a
    have a' : ps PR (NF.bl (ix (idVtx 7))) 5 = 0 := by rw [ix0]; exact a
    exact ps_zero (x := row0) (by decide) a' v q
  · exact r.2 v q

theorem next_lane {t : List R} {b U u y : Nat} (h : PInv b t U u y) {x : R} (hx : 1 ≤ x.len ∧ x.len ≤ 6)
    (link : ∀ s z, t = s ++ [z] → edge z x = 3) (pw : (rowsEntries (t ++ [x])).Pairwise apart) :
    ∃ i < 30, NF.sc y (i/6) = ix x.entry ∧ x.len = i%6+1 := by
  obtain ⟨s,z,e,lz,hy⟩ := h.last
  have ap : apart z.lastEntry x.entry := by
    rw [entries_cat, List.pairwise_append] at pw
    refine pw.2.2 _ ?_ _ (by rw [entries_one]; exact x.entry_mem hx.1)
    rw [e, entries_cat, entries_one]
    exact List.mem_append_right _ (z.lastEntry_mem lz)
  obtain ⟨j,hj,q⟩ := scF (link s z e) ap
  refine ⟨6*j+(x.len-1), by omega, ?_, by omega⟩
  rw [show (6*j+(x.len-1))/6 = j by omega, hy, q]

theorem cov_ok {b T : Nat} (n : Nat) {L : List (List Nat)} {t E : List R} {U u y : Nat} (h : PInv b t U u y)
    (yes : cov b T n L U u y = true)
    (lens : ∀ x ∈ E, 1 ≤ x.len ∧ x.len ≤ 6) (pw : (rowsEntries (t ++ E)).Pairwise apart)
    (ch : List.IsChain (fun x y => edge x y = 3) (t ++ E))
    (pos : ∀ a c, E = a ++ c → a ≠ [] → 0 < total' (plain 50 b) (t ++ a)) (big : (T:Int) ≤ total' (plain 50 b) (t ++ E)) :
    ∃ l ∈ L, ∃ s E', E = s ++ E' ∧ Enc y l s := by
  induction n generalizing L t E U u y with
  | zero => simp [cov] at yes
  | succ n ih =>
    unfold cov at yes
    rcases or_t.mp yes with q|q
    · obtain ⟨l,hl,q⟩ := List.any_eq_true.mp q
      rw [List.isEmpty_iff.mp q] at hl
      exact ⟨[],hl,[],E,rfl,trivial⟩
    obtain ⟨less,q⟩ := and_t.mp q
    have less := ble_t.mp less
    cases E with
    | nil =>
      rw [List.append_nil, ← h.sum] at big
      have : u < T := less
      omega
    | cons x E =>
      have hx := lens x (by simp)
      have pw' : (rowsEntries ((t ++ [x]) ++ E)).Pairwise apart := by simpa using pw
      have pw1 : (rowsEntries (t ++ [x])).Pairwise apart := by rw [entries_cat] at pw'; exact (List.pairwise_append.mp pw').1
      obtain ⟨i,hi,e1,e2⟩ := next_lane h hx (by
        rintro s z rfl
        have := (List.isChain_append.mp ch).2.2 z (by simp) x (by simp)
        exact this) pw1
      have st := inv_step h hx pw1 (pos [x] E rfl (by simp))
      have q := all_ok q i hi
      simp only [ev_eq] at q
      rw [show Nat.div i 6 = i/6 from rfl, e1, show Nat.mod i 6 = x.len - 1 by change i%6 = _; omega] at q
      have ls : NF.ls (ix x.entry) (x.len-1) = ix x.lastEntry := fwd.ls_ok x hx.1 hx.2
      rcases or_t.mp q with q|q
      · rw [show Nat.land U (mk (NF.bl (ix x.entry)) (x.len-1)) = 0 from st.1] at q
        exact absurd q (by decide)
      rcases or_t.mp q with q|q
      · have := ble_t.mp q
        have := st.2.1
        change u + 50 ≤ b * (5 - (x.len-1)) at *
        omega
      obtain ⟨l,hl,s,E',hs,he⟩ := ih (t := t ++ [x]) (E := E) st.2.2 q (fun w hw => lens w (by simp [hw])) pw'
        (by simpa using ch) (by
          intro a c hac ne
          have := pos (x::a) c (by rw [hac]; rfl) (by simp)
          simpa using this) (by simpa using big)
      obtain ⟨l',hl',m⟩ := List.mem_filterMap.mp hl
      cases l' with
      | nil => simp at m
      | cons j r =>
        by_cases ej : Nat.beq i j = true
        · simp only [ej, if_true, Option.some.injEq] at m
          have ej := beq_t.mp ej
          subst ej; subst m
          exact ⟨_,hl',x::s,E',by rw [hs]; rfl,hi,e1,e2,by rw [← ls]; exact he⟩
        · simp [ej] at m

end N7
