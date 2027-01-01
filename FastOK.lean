import Fast
import Dead

/-!
The compiled program is right.
Modified from Bruno Bucciotti's `Sound.lean` and `Dead.lean` (MIT License, see NOTICE.md): `dead_good` and `dead_ofT` are his
`deadC_ok` and `dead_of` with other hypotheses.
-/
namespace N7.Fast
open SuperpermLowerBounds Hunter PreimageChain IntervalBound
set_option exponentiation.threshold 40000
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

theorem getC_eq (t : T) (x : Nat) : getC t x = get t x := by
  induction t generalizing x with
  | lf v => rfl
  | nd a b iha ihb =>
    have e : get (.nd a b) x = @Nat.rec (fun _ => Nat) (get a (x/2)) (fun _ _ => get b (x/2)) (x%2) := rfl
    rw [e, getC, iha, ihb]
    rcases Nat.mod_two_eq_zero_or_one x with h|h <;> rw [h] <;> rfl

theorem blC_eq (t : T) : blC t = (netOf t).bl := by funext x i; unfold blC; rw [getC_eq]; rfl
theorem lsC_eq (t : T) : lsC t = (netOf t).ls := by funext x i; unfold lsC; rw [getC_eq]; rfl
theorem scC_eq (t : T) : scC t = (netOf t).sc := by funext x i; unfold scC; rw [getC_eq]; rfl
theorem mkC_eq (bl : Nat → Nat) (e : Nat) : mkC bl e = mk bl e := by
  induction e with
  | zero => rfl
  | succ e ih => rw [mkC, mk, ih]
theorem prC_eq (PR c : Nat) : prC PR c = pr PR c := rfl
theorem psN_eq (PR : Nat) (bl : Nat → Nat) (e : Nat) : psN PR bl e = ps PR bl e := by
  induction e with
  | zero => rfl
  | succ e ih => rw [psN, ps, ih, prC_eq]
theorem sumC_eq (PR n : Nat) : sumC PR n = sumP PR n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumC, ih]; rfl
theorem allN_ok {f : Nat → Bool} {n : Nat} (h : allN f n = true) : ∀ x < n, f x = true := by
  induction n with
  | zero => intro x hx; omega
  | succ n ih =>
    rw [allN, Bool.and_eq_true] at h
    intro x hx
    by_cases e : x = n
    · subst e; exact h.1
    · exact ih h.2 x (by omega)
theorem allN_eq (f : Nat → Bool) (n : Nat) : allN f n = all f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [allN, ih]; rfl

theorem tab_get {n m : Nat} (f : Nat → Nat → Nat) {x j : Nat} (hx : x < n) (hj : j < m) : (tabOf n m f).getD (m*x+j) 0 = f x j := by
  have lt : m*x+j < n*m := by
    have : m*(x+1) ≤ m*n := Nat.mul_le_mul_left m hx
    rw [Nat.mul_succ] at this
    rw [Nat.mul_comm n m]
    omega
  have p : 0 < m := by omega
  unfold tabOf
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dif_pos lt, Option.getD_some]
  dsimp only
  rw [Nat.mul_add_div p, Nat.div_eq_of_lt hj, Nat.mul_add_mod, Nat.mod_eq_of_lt hj, Nat.add_zero]

/-- the tables say what the net says -/
structure TabOK (t : Tabs) (N : Net) : Prop where
  ls : ∀ x < 5040, ∀ e < 6, t.ls.getD (6*x+e) 0 = N.ls x e
  sc : ∀ x < 5040, ∀ k < 5, t.sc.getD (5*x+k) 0 = N.sc x k
  ms : ∀ x < 5040, ∀ e < 6, t.ms.getD (6*x+e) 0 = mk (N.bl x) e
  bl : ∀ x < 5040, ∀ e < 6, t.bl.getD (6*x+e) 0 = N.bl x e
theorem tabs_ok (t : T) : TabOK (tabs t) (netOf t) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx e he; unfold tabs; dsimp only; rw [tab_get _ hx he, lsC_eq]
  · intro x hx e he; unfold tabs; dsimp only; rw [tab_get _ hx he, scC_eq]
  · intro x hx e he; unfold tabs; dsimp only; rw [tab_get _ hx he, mkC_eq, blC_eq]
  · intro x hx e he; unfold tabs; dsimp only; rw [tab_get _ hx he, blC_eq]

theorem psC_eq {PR : Nat} {bl bl' : Nat → Nat} (e : Nat) (h : ∀ i ≤ e, bl i = bl' i) (lt : ∀ i ≤ e, bl' i < 720) :
    psC (tabOf 720 1 fun c _ => prC PR c) bl e = ps PR bl' e := by
  have one : ∀ c < 720, (tabOf 720 1 fun c _ => prC PR c).getD c 0 = pr PR c := by
    intro c hc
    have := tab_get (n := 720) (m := 1) (fun c _ => prC PR c) hc (j := 0) (by decide)
    rw [Nat.one_mul, Nat.add_zero] at this
    rw [this]; rfl
  induction e with
  | zero => rw [psC, ps, h 0 (le_refl _), one _ (lt 0 (le_refl _))]
  | succ e ih => rw [psC, ps, ih (fun i hi => h i (by omega)) (fun i hi => lt i (by omega)), h _ (le_refl _), one _ (lt _ (le_refl _))]

theorem sums_ok {t : Tabs} {tr : T} {N : Net} (ok : TabOK t N) (tb : Tab tr N) (PR : Nat) :
    ∀ x < 5040, ∀ e < 6, (sums t PR).getD (6*x+e) 0 = ps PR (N.bl x) e := by
  intro x hx e he
  unfold sums
  dsimp only
  rw [tab_get _ hx he]
  exact psC_eq e (fun i hi => ok.bl x hx i (by omega)) fun i hi => tb.bl_lt x hx i (by omega)

/-- an environment for a rule -/
structure EnvOK (E : Env) (N : Net) (r : Rule) : Prop where
  t : TabOK E.t N
  ps : ∀ x < 5040, ∀ e < 6, E.ps.getD (6*x+e) 0 = N7.ps r.PR (N.bl x) e
  kap : E.kap = r.kap
  G : E.G = r.G
  A : ∀ e < 6, E.A.getD e 0 = r.a e
  D : ∀ e < 6, E.D.getD e 0 = r.d e
  al : ∀ u, ∀ e < 6, r.al u e = true → r.d e + E.s ≤ u + r.a e
  T : ∀ u, r.fl u = true → E.T ≤ u
  sc_lt : ∀ x < 5040, ∀ k < 5, N.sc x k < 5040
  ls_lt : ∀ x < 5040, ∀ e < 6, N.ls x e < 5040

theorem lane_ok {E : Env} {N : Net} {r : Rule} (ok : EnvOK E N r) {f : Nat → Nat → Nat → Nat → Bool}
    (hf : ∀ U u z y, y < 5040 → f U u z y = true → Good N r ⟨U,u,z,y⟩) {s : State} {k e : Nat} (hy : s.y < 5040) (hk : k < 5) (he : e < 6)
    (h : lane E f s.used s.u s.z (N.sc s.y k) e = true) (al : Allowed N r s k e) : Good N r (nextS N r s k e) := by
  have hx := ok.sc_lt _ hy k hk
  obtain ⟨free,big,_,a⟩ := al
  have a := ok.al _ e he a
  unfold lane at h
  dsimp only at h
  rw [ok.ps _ hx e he, ok.kap, ok.A e he, ok.D e he, ok.t.ms _ hx e he, ok.t.ls _ hx e he, if_neg (by omega), if_neg (by omega), if_pos free] at h
  exact hf _ _ _ _ (ok.ls_lt _ hx e he) h

theorem link_ok {E : Env} {f : Nat → Nat → Nat → Nat → Bool} {U u z x : Nat} (h : link E f U u z x = true) :
    ∀ e < 6, lane E f U u z x e = true := by
  unfold link at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h5,h4,h3,h2,h1,h0⟩ := h
  intro e he
  interval_cases e <;> assumption

theorem srch_ok {E : Env} {N : Net} {r : Rule} (ok : EnvOK E N r) (n : Nat) :
    ∀ U u z y, y < 5040 → srch E n U u z y = true → Good N r ⟨U,u,z,y⟩ := by
  induction n with
  | zero => intro U u z y _ h; simp [srch] at h
  | succ n ih =>
    intro U u z y hy h
    rw [srch] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨top,l0,l1,l2,l3,l4⟩ := h
    refine Good.mk _ ?_ ?_
    · intro fl
      have := ok.T _ fl
      have g := ok.G
      change E.T ≤ u at this
      change z ≤ r.G
      omega
    · intro k hk e he al
      have sc := ok.t.sc y hy
      refine lane_ok ok ih (s := ⟨U,u,z,y⟩) hy hk he ?_ al
      have s0 := sc 0 (by decide); have s1 := sc 1 (by decide); have s2 := sc 2 (by decide); have s3 := sc 3 (by decide); have s4 := sc 4 (by decide)
      rw [Nat.add_zero] at s0
      rw [s0] at l0; rw [s1] at l1; rw [s2] at l2; rw [s3] at l3; rw [s4] at l4
      interval_cases k
      · exact link_ok l0 e he
      · exact link_ok l1 e he
      · exact link_ok l2 e he
      · exact link_ok l3 e he
      · exact link_ok l4 e he

theorem six_get (v : Nat) : ∀ e < 6, (six v).getD e 0 = v := by intro e he; interval_cases e <;> rfl
theorem holes_get (b : Nat) : ∀ e < 6, (holes b).getD e 0 = b*(5-e) := by intro e he; interval_cases e <;> rfl
theorem okF : TabOK tF NF := tabs_ok trF
theorem okB : TabOK tB NB := tabs_ok trB

attribute [local irreducible] tF tB sums
theorem envN_ok (PR kap G : Nat) : EnvOK (envN PR kap G) NF (ruleN PR kap G) :=
  ⟨okF,sums_ok okF tabF PR,rfl,rfl,six_get 0,six_get 0,fun _ _ _ _ => Nat.zero_le _,fun _ _ => Nat.zero_le _,tabF.sc_lt,tabF.ls_lt⟩
theorem envR_ok (b T PR kap G : Nat) : EnvOK (envR b T PR kap G) NF (ruleR PR kap G b T) := by
  refine ⟨okF,sums_ok okF tabF PR,rfl,rfl,six_get 50,holes_get b,?_,?_,tabF.sc_lt,tabF.ls_lt⟩
  · intro u e _ h
    exact (of_decide_eq_true h).1
  · intro u h
    exact of_decide_eq_true h
theorem envL_ok (b PR kap G : Nat) : EnvOK (envL b PR kap G) NB (ruleL PR kap G b) := by
  refine ⟨okB,sums_ok okB tabB PR,rfl,rfl,holes_get b,six_get 50,?_,fun _ _ => Nat.zero_le _,tabB.sc_lt,tabB.ls_lt⟩
  intro u e _ h
  exact (of_decide_eq_true h).1

theorem riC_eq (r : Nat) : riC r = ri r := getC_eq rg r
theorem rwC_eq (r j : Nat) : rwC r j = rw' r j := by unfold rwC; rw [riC_eq]; rfl
theorem rbC_eq (r j : Nat) : rbC r j = rb r j := by unfold rbC; rw [riC_eq]; rfl
theorem rmC_eq (r : Nat) : rmC r = rm r := by unfold rmC; rw [riC_eq]; rfl
theorem rPC_eq (PR r : Nat) : rPC PR r = rP PR r := by unfold rPC rP; simp only [rbC_eq, prC_eq]

theorem gapF_ok {PR kap G U : Nat} (h : gapF PR kap G U = true) : ∀ r < 840, RingOK PR kap G U r := by
  intro r hr
  have h := allN_ok h r hr
  unfold ring at h
  simp only [rPC_eq, rbC_eq, rmC_eq, prC_eq, rwC_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨a,g⟩ := h
  constructor
  · intro j hj
    exact of_decide_eq_true (allN_ok a j hj)
  · intro big dis j hj
    rcases g with g|g|g
    · omega
    · exact absurd dis g
    · exact srch_ok (envN_ok PR kap G) 1000 _ _ _ _ (rw_lt hr hj) (allN_ok g j hj)

theorem pathF_eq (b PR U' u' y' : Nat) (p : List Nat) (U u y : Nat) : pathF b PR U' u' y' p U u y = chkW b PR U' u' y' p U u y := by
  induction p generalizing U u y with
  | nil => rfl
  | cons i p ih =>
    have e : chkW b PR U' u' y' (i::p) U u y = and (Nat.ble (Nat.succ i) 30) (ev (Nat.div i 6) fun k => ev (Nat.mod i 6) fun e => ev (NF.sc y k) fun x =>
        and (Nat.beq (ps PR (NF.bl x) e) 0)
        (ev (Nat.add U (mk (NF.bl x) e)) fun U => ev (Nat.sub (Nat.add u 50) (Nat.mul b (Nat.sub 5 e))) fun u => ev (NF.ls x e) fun y =>
          chkW b PR U' u' y' p U u y)) := rfl
    rw [e]
    simp only [ev_eq]
    rw [pathF]
    rw [ih, psN_eq, mkC_eq, blC_eq, lsC_eq, scC_eq]
    rfl
theorem startF_eq (b PR U' u' y' : Nat) (p : List Nat) : startF b PR U' u' y' p = chkS b PR U' u' y' p := by
  unfold startF chkS
  simp only [ev_eq]
  rw [pathF_eq, psN_eq, mkC_eq, blC_eq, lsC_eq]

theorem headF_ok {M b q : Nat} {more : Bool} {c : Crt} (h : headF M b q more c = true) :
    Head M b q more c.p c.PR c.kap c.G c.L c.U c.u c.y c.W c.z := by
  apply head_ok
  unfold headF at h
  rw [startF_eq, sumC_eq] at h
  exact h

/-- a chain of the family that is cut at its last minimum, starts there with the row of the identity and has the plain sum `T` or more -/
structure StartT (F : List (List R)) (b T : Nat) (pre P : List R) : Prop where
  mem : ∃ X Y, F = X ++ (pre ++ P) :: Y
  head : ∃ t, P = (⟨idVtx 7,6⟩ : R) :: t
  up : ∀ a c, P = a ++ c → a ≠ [] → 0 < total' (plain 50 b) a
  down : ∀ a c, pre = a ++ c → total' (plain 50 b) c ≤ 0
  big : (T:Int) ≤ total' (plain 50 b) P
theorem StartT.zero {F : List (List R)} {b T : Nat} {pre P : List R} (h : StartT F b T pre P) : StartT F b 0 pre P :=
  ⟨h.mem,h.head,h.up,h.down,le_trans (by exact_mod_cast Nat.zero_le T) h.big⟩
/-- no counter-example has such a chain that begins along `p` -/
def DeadT (M b T : Nat) (Q : Nat → Prop) (p : List Nat) : Prop :=
  ∀ K pre s E, Counter M K reps → Q K.length → StartT K b T pre (row0 :: (s ++ E)) → Enc (NF.ls 0 5) p s → False
theorem DeadT.dead {M b T : Nat} {Q : Nat → Prop} {p : List Nat} (h : DeadT M b T Q p)
    (hT : ∀ k, Q k → ∀ t : Int, 720 * b + (6*b-50) * ((k:Int) - M) ≤ k * t → (T:Int) ≤ t) : Dead M b Q p :=
  fun K pre s E c q st e => h K pre s E c q ⟨st.mem,st.head,st.up,st.down,hT _ q _ st.big⟩ e

/-- `deadC_ok` of `Dead`, with the search as a hypothesis -/
theorem dead_good {M b T : Nat} {p : List Nat} {U u y : Nat} (h0 : 0 < b) (hb : b ≤ 100) (h1 : chkS b 0 U u y p = true)
    (good : Good NF (ruleR 0 0 0 b T) ⟨U,u,1,y⟩) (Q : Nat → Prop) : DeadT M b T Q p := by
  intro K pre s E cn hq st enc
  obtain ⟨X,Y,hK⟩ := st.mem
  have mem : pre ++ (row0 :: (s ++ E)) ∈ K := by rw [hK]; simp
  have sub : List.Sublist (row0 :: (s ++ E)) K.flatten :=
    (List.sublist_append_right _ _).trans (List.sublist_flatten_of_mem mem)
  have lens : ∀ x ∈ row0 :: (s ++ E), 1 ≤ x.len ∧ x.len ≤ 6 := fun x hx => cn.lens x (sub.subset hx)
  have pw : (rowsEntries ((row0 :: s) ++ E)).Pairwise apart := cn.distinct.sublist (entries_sub sub)
  have few := few_rows lens pw
  rw [entries_cat, List.pairwise_append] at pw
  have pos : ∀ a c, row0 :: (s ++ E) = a ++ c → a ≠ [] → 0 < total' (plain 50 b) a := fun a c e ne => st.up a c e ne
  obtain ⟨inv,_⟩ := start_ok (E := E) h1 (fun x hx => lens x (by simp [hx])) enc pw.1 pos
  obtain ⟨m,w,hm,lw,hy⟩ := inv.last
  have wP : w ∈ row0 :: s := by rw [hm]; simp
  have ch : List.IsChain (fun x y => edge x y = 3) (row0 :: (s ++ E)) := (chain_of_seams (cn.links _ mem).2).right_of_append
  have pE : ∀ a, (u:Int) + total' (plain 50 b) a = total' (plain 50 b) ((row0 :: s) ++ a) := by
    intro a
    rw [total_append, ← inv.sum]
  have zero : ∀ A : List R, total' (score 0 0) A = 0 := by
    intro A
    have : ∀ x, score 0 0 x = 0 := by
      intro x
      unfold score
      have : ∀ v ∈ x.entries.map (gn 0), v = 0 := by
        intro v hv
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp hv
        unfold gn pr
        simp
      rw [List.sum_eq_zero this]; rfl
    unfold total'
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
    exact this x
  have w := walk (d := fwd) (r := ruleR 0 0 0 b T) (U := U) (Nat.zero_le _) E (x := w) (s := ⟨U,u,1,y⟩) (O := fun _ => False) lw good hy
    (fun v hv => Or.inl hv)
    (by
      refine ⟨fun x hx => lens x (by simp [hx]), ?_, ?_, pw.2.1⟩
      · intro x hx a ha
        by_contra no
        obtain ⟨c,hc,e⟩ := (inv.bits (cl a)).mp (by simpa using no)
        exact cl_ne (pw.2.2 c hc a (List.mem_flatMap.mpr ⟨x,hx,ha⟩)) e
      · rintro x hx a ha o (ho|ho)
        · exact pw.2.2 o (List.mem_flatMap.mpr ⟨w,wP,ho⟩) a (List.mem_flatMap.mpr ⟨x,hx,ha⟩)
        · exact ho.elim)
    (by
      apply follows_of_chain
      have : row0 :: (s ++ E) = m ++ (w :: E) := by
        change (row0 :: s) ++ E = _
        rw [hm]; simp
      rw [this] at ch
      exact ch.right_of_append)
    (by
      apply uokR E (fun x hx => lens x (by simp [hx]))
      · intro a c e ne
        rw [pE a]
        exact pos _ c (by rw [e]; simp) (by simp)
      · intro a c e
        rw [pE a]
        have := (plain_bounds hb (L := (row0 :: s) ++ a) (by
          intro x hx
          apply lens
          rw [e]
          have : (row0 :: s) ++ a ⊆ row0 :: (s ++ (a ++ c)) := by
            rw [show row0 :: (s ++ (a ++ c)) = ((row0 :: s) ++ a) ++ c by simp]
            exact List.subset_append_left _ _
          exact this hx)).1
        have l : ((row0 :: s) ++ a).length ≤ (row0 :: (s ++ E)).length := by rw [e]; simp
        norm_num at this ⊢
        simp only [List.length_append, List.length_cons] at l few this
        omega
      · rw [pE E]; exact st.big)
    (by
      intro a c _ _
      right
      change total' (score 0 0) c ≤ _
      rw [zero]
      exact Int.natCast_nonneg _)
    (by
      right
      intro a c _
      change ((1:Nat):Int) + total' (score 0 0) a ≤ _
      rw [zero]; norm_num)
  change ((1:Nat):Int) + total' (score 0 0) E ≤ _ at w
  rw [zero] at w
  norm_num at w
  exact Nat.not_succ_le_zero 0 w

/-- `dead_of` of `Sound` for a chain with the plain sum `T` -/
theorem dead_ofT {M b T q : Nat} {more : Bool} {p : List Nat} {PR kap G L U u y W z : Nat} (hb : b ≤ 100)
    (h : Closed M b T q more p PR kap G L U u y W z) (Q : Nat → Prop)
    (hQ : ∀ k, Q k → if more then q ≤ k else k = q) : DeadT M b T Q p := by
  intro K pre s E cn hq st enc
  obtain ⟨X,Y,hK⟩ := st.mem
  set P₀ := row0 :: s with hP
  have flat : K.flatten.Perm (P₀ ++ (X.flatten ++ (pre ++ (E ++ Y.flatten)))) := by
    rw [hK]
    simp only [List.flatten_append, List.flatten_cons]
    rw [show X.flatten ++ (pre ++ (row0 :: (s ++ E)) ++ Y.flatten) =
      (X.flatten ++ pre) ++ (P₀ ++ (E ++ Y.flatten)) by simp [hP]]
    refine (List.perm_append_comm_assoc _ _ _).trans ?_
    simp
  set Rest := X.flatten ++ (pre ++ (E ++ Y.flatten)) with hRest
  have lens : ∀ x ∈ P₀ ++ Rest, 1 ≤ x.len ∧ x.len ≤ 6 := fun x hx => cn.lens x (flat.mem_iff.mpr hx)
  have pw : (rowsEntries P₀ ++ rowsEntries Rest).Pairwise apart := by
    rw [← entries_cat]
    exact (entries_perm flat).pairwise cn.distinct (fun a => apart_symm a)
  have few := few_rows lens (by rw [entries_cat]; exact pw)
  rw [List.length_append] at few
  rw [List.pairwise_append] at pw
  have pos : ∀ a c, row0 :: (s ++ E) = a ++ c → a ≠ [] → 0 < total' (plain 50 b) a := fun a c e ne => st.up a c e ne
  obtain ⟨inv,zero⟩ := start_ok (E := E) h.path (fun x hx => lens x (by simp [hP, hx])) enc pw.1 pos
  have freeOf : ∀ v, (∀ a ∈ rowsEntries P₀, apart a v) → U.testBit (cl v) = false := by
    intro v hv
    by_contra no
    obtain ⟨a,ha,e⟩ := (inv.bits (cl v)).mp (by simpa using no)
    exact cl_ne (hv a ha) e
  have looseOf : ∀ M : List R, M.Sublist Rest → Loose U (fun _ => False) M := by
    intro M sub
    refine ⟨fun x hx => lens x (List.mem_append_right _ (sub.subset hx)), ?_, fun _ _ _ _ _ f => f.elim,
      pw.2.1.sublist (entries_sub sub)⟩
    intro x hx a ha
    apply freeOf
    intro b hb
    exact pw.2.2 b hb a (List.mem_flatMap.mpr ⟨x,sub.subset hx,ha⟩)
  have links : ∀ L ∈ K, List.IsChain (fun x y => edge x y = 3) L := fun L hL => chain_of_seams (cn.links L hL).2
  let sc := score PR kap
  have gap : ∀ M : List R, M.Sublist Rest → List.IsChain (fun x y => edge x y = 3) M → total' sc M ≤ G := by
    intro M sub ch
    obtain ⟨u,v,e,le,up,_⟩ := last_minimum (M.map sc)
    obtain ⟨a,b,rfl,rfl,rfl⟩ := List.map_eq_append_iff.mp e
    refine le_trans le ?_
    apply stretch h.hG h.gap (looseOf b ((List.sublist_append_right a b).trans sub)) ch.right_of_append
    · intro y t e
      apply follows_of_chain
      rw [← e]
      exact ch.right_of_append
    · intro a' b' hab ne
      exact up (a'.map sc) (b'.map sc) (by rw [hab, List.map_append]) (by simpa using ne)
  have big : pre ++ (row0 :: (s ++ E)) ∈ K := by rw [hK]; simp
  have ch := links _ big
  have chP := ch.right_of_append
  have away : ∀ x ∈ P₀, ∀ M : List R, M.Sublist Rest → Loose U (fun o => o ∈ x.entries ∨ False) M := by
    intro x hx M sub
    have l := looseOf M sub
    refine ⟨l.lens,l.free,?_,l.pw⟩
    rintro y hy a ha o (ho|ho)
    · exact pw.2.2 o (List.mem_flatMap.mpr ⟨x,hx,ho⟩) a (List.mem_flatMap.mpr ⟨y,sub.subset hy,ha⟩)
    · exact ho.elim
  have subE : E.Sublist Rest := by
    rw [hRest]
    exact ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _)
  have subPre : pre.Sublist Rest := by
    rw [hRest]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  have x₀P : row0 ∈ P₀ := by simp [hP]
  have rep : ∀ O : Vtx 7 → Prop, Rep U U O := fun O v hv => Or.inl hv
  have kpos : 1 ≤ K.length := by rw [hK]; simp; omega
  -- the target of the chain
  have goal : (T:Int) ≤ total' (plain 50 b) (P₀ ++ E) := st.big
  -- the right side
  have right : z ≠ 0 → (z:Int) + total' sc E ≤ G := by
    intro nz
    have good := h.right.resolve_left nz
    obtain ⟨m,w,hm,lw,hy⟩ := inv.last
    change P₀ = m ++ [w] at hm
    have wP : w ∈ P₀ := by rw [hm]; simp
    have pE : ∀ a c, E = a ++ c → (u:Int) + total' (plain 50 b) a = total' (plain 50 b) (P₀ ++ a) := by
      intro a c _
      rw [total_append, ← inv.sum]
    refine walk (d := fwd) (r := ruleR PR kap G b T) (U := U) h.hG E (x := w) (s := ⟨U,u,z,y⟩) (O := fun _ => False) lw good hy
      (rep _) (away w wP E subE) ?_ ?_ ?_ ?_
    · apply follows_of_chain
      have : row0 :: (s ++ E) = m ++ (w :: E) := by
        change P₀ ++ E = _
        rw [hm]; simp
      rw [this] at chP
      exact chP.right_of_append
    · apply uokR E (fun x hx => lens x (List.mem_append_right _ (subE.subset hx)))
      · intro a c e ne
        rw [pE a c e]
        exact pos _ c (by rw [e, hP]; simp) (by simp [hP])
      · intro a c e
        rw [pE a c e]
        have := (plain_bounds hb (L := P₀ ++ a) (by
          intro x hx
          apply lens
          rcases List.mem_append.mp hx with q|q
          · exact List.mem_append_left _ q
          · exact List.mem_append_right _ (subE.subset (by rw [e]; exact List.mem_append_left _ q)))).1
        have l : a.length ≤ Rest.length := by
          refine le_trans ?_ subE.length_le
          rw [e]; simp
        rw [List.length_append] at this
        push_cast at this
        norm_num
        omega
      · rw [pE E [] (by simp)]; exact goal
    · intro a c e _
      right
      subst e
      exact gap c ((List.sublist_append_right a c).trans subE) (by
        have : row0 :: (s ++ (a ++ c)) = (P₀ ++ a) ++ c := by simp [hP]
        rw [this] at chP
        exact chP.right_of_append)
    · right
      intro a c e
      subst e
      have := gap a ((List.sublist_append_left a c).trans subE) (by
        have : row0 :: (s ++ (a ++ c)) = P₀ ++ (a ++ c) := by simp [hP]
        rw [this] at chP
        exact chP.right_of_append.left_of_append)
      have := h.cap
      change (z:Int) + total' sc a ≤ 8191
      omega
  -- the left side
  have rev : ∀ (f : R → Int) (A : List R), total' f A.reverse = total' f A := by
    intro f A; simp [total', List.sum_reverse]
  have left : total' sc pre ≤ L := by
    have lo : Loose U (fun o => o ∈ row0.entries ∨ False) pre.reverse := by
      have l := away row0 x₀P pre subPre
      refine ⟨fun x hx => l.lens x (List.mem_reverse.mp hx), fun x hx => l.free x (List.mem_reverse.mp hx),
        fun x hx => l.away x (List.mem_reverse.mp hx), ?_⟩
      exact (entries_perm (List.reverse_perm pre)).symm.pairwise l.pw (fun a => apart_symm a)
    have back : ∀ a c, pre.reverse = a ++ c → pre = c.reverse ++ a.reverse := by
      intro a c e
      rw [← List.reverse_append, ← e, List.reverse_reverse]
    have cp := ch.left_of_append
    have w := walk (d := bwd) (r := ruleL PR kap G b) (U := U) h.hG pre.reverse (x := row0) (s := ⟨U,0,G-L,0⟩) (O := fun _ => False)
      (by decide) h.left ix0.symm (rep _) lo
      (by
        apply follows_back
        have : (pre ++ [row0]).reverse = row0 :: pre.reverse := by simp
        rw [← this]
        have c1 : List.IsChain (fun x y => edge x y = 3) (pre ++ [row0]) := by
          have : pre ++ (row0 :: (s ++ E)) = (pre ++ [row0]) ++ (s ++ E) := by simp
          rw [this] at ch
          exact ch.left_of_append
        exact List.isChain_reverse.mpr c1)
      (by
        apply uokL pre.reverse lo.lens _ _ (by omega)
        · intro a c e
          have := st.down _ _ (back a c e)
          rw [rev] at this
          simpa using this
        · intro a c e
          have lb := (plain_bounds hb (L := a) (fun x hx => lo.lens x (by rw [e]; exact List.mem_append_left _ hx))).2
          have l : a.length ≤ Rest.length := by
            refine le_trans ?_ subPre.length_le
            rw [← List.length_reverse (as := pre), e]; simp
          have l2 : a.length ≤ 720 := by omega
          norm_num
          omega)
      (by
        intro a c e _
        right
        have e := back a c e
        have r := rev sc c
        change total' sc c ≤ G
        rw [← r]
        rw [e] at cp subPre
        exact gap _ ((List.sublist_append_left _ _).trans subPre) cp.left_of_append)
      (Or.inl fun _ => rfl)
    change ((G-L : Nat) : Int) + total' sc pre.reverse ≤ G at w
    rw [rev] at w
    have := h.hL
    omega
  -- the start itself
  have mid : total' sc P₀ = -(kap:Int) * P₀.length := by
    have : ∀ Q : List R, (∀ x ∈ Q, x ∈ P₀) → total' sc Q = -(kap:Int) * Q.length := by
      intro Q
      induction Q with
      | nil => intro _; simp [total']
      | cons x t ih =>
        intro hQ
        have z0 : (x.entries.map (gn PR)).sum = 0 := by
          apply List.sum_eq_zero
          intro w hw
          obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
          unfold gn
          rw [zero a (List.mem_flatMap.mpr ⟨x,hQ x (by simp),ha⟩)]
          rfl
        have := ih (fun y hy => hQ y (by simp [hy]))
        simp only [total', List.map_cons, List.sum_cons, List.length_cons] at this ⊢
        rw [this]
        simp only [sc, score, z0]
        push_cast; ring
    exact this P₀ (fun _ h => h)
  have bp : BlockPrice (gn PR) := by
    intro a b k
    unfold gn
    rw [cl_rot k]
  have tot := counter_score cn (gn PR) bp kap (fair_all h.gap)
  have sW : (reps.map (gn PR)).sum = (W:Int) := by
    rw [← h.sum, sumP_eq]
    exact reps_sum fun i => (pr PR i : Int)
  rw [sW] at tot
  have others : ∀ Z : List (List R), (∀ x ∈ Z, x ∈ K ∧ x.Sublist Rest) → (Z.map (total' sc)).sum ≤ Z.length * G := by
    intro Z
    induction Z with
    | nil => intro _; simp
    | cons x t ih =>
      intro hZ
      have := ih (fun y hy => hZ y (by simp [hy]))
      have g := gap x (hZ x (by simp)).2 (links x (hZ x (by simp)).1)
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      push_cast
      rw [add_mul, one_mul]
      omega
  have ox := others X (fun x hx => ⟨by rw [hK]; simp [hx], by
    rw [hRest]; exact (List.sublist_flatten_of_mem hx).trans (List.sublist_append_left _ _)⟩)
  have oy := others Y (fun x hx => ⟨by rw [hK]; simp [hx], by
    rw [hRest]
    exact (((List.sublist_flatten_of_mem hx).trans (List.sublist_append_right _ _)).trans
      (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _)⟩)
  have cnt : (K.length:Int) = X.length + Y.length + 1 := by rw [hK]; simp; ring
  have sumK : (K.map fun x => total' (fun y => -(kap:Int) + (y.entries.map (gn PR)).sum) x).sum =
      (X.map (total' sc)).sum + (total' sc pre + (total' sc P₀ + total' sc E)) + (Y.map (total' sc)).sum := by
    change (K.map (total' sc)).sum = _
    rw [hK, List.map_append, List.map_cons, List.sum_append, List.sum_cons, total_append,
      show row0 :: (s ++ E) = P₀ ++ E from rfl, total_append]
    ring
  rw [sumK, mid] at tot
  have all : (X.length:Int) * G + Y.length * G = (K.length - 1) * G := by rw [cnt]; ring
  have extra : (kap:Int) * q - (q-1) * G ≤ kap * K.length - (K.length - 1) * G := by
    have hq := hQ _ hq
    cases hm : more with
    | false =>
      rw [hm] at hq
      have : K.length = q := by simpa using hq
      rw [this]
    | true =>
      rw [hm] at hq
      have hq' : q ≤ K.length := by simpa using hq
      have gk : (G:Int) ≤ kap := by exact_mod_cast h.up hm
      have d : (0:Int) ≤ (K.length:Int) - q := by omega
      nlinarith [mul_nonneg d (sub_nonneg.mpr gk)]
  have lp : P₀.length = p.length + 1 := by
    have : ∀ (p : List Nat) (y : Nat) (s : List R), Enc y p s → s.length = p.length := by
      intro p
      induction p with
      | nil => intro y s h; cases s with
        | nil => rfl
        | cons _ _ => exact h.elim
      | cons i p ih => intro y s h; cases s with
        | nil => exact h.elim
        | cons x t => rw [List.length_cons, List.length_cons, ih _ _ h.2.2.2]
    rw [hP, List.length_cons, this _ _ _ enc]
  have bal : (kap:Int) * M + L + (q-1) * G + G + 1 ≤ W + kap * (q + (p.length+1)) + z := by
    have := h.bal
    have q1 := h.q1
    zify [q1] at this
    exact this
  rw [lp] at tot
  have fin : (G:Int) + 1 ≤ z + total' sc E := by
    push_cast at tot
    nlinarith
  by_cases nz : z = 0
  · subst nz
    have := gap E subE (by
      have : row0 :: (s ++ E) = P₀ ++ E := rfl
      rw [this] at chP
      exact chP.right_of_append)
    push_cast at fin
    omega
  · have := right nz
    omega

theorem good_okT {M b T q : Nat} {more : Bool} {c : Crt} (h0 : 0 < b) (hb : b ≤ 100) (h : good M b T q more c = true) (Q : Nat → Prop)
    (hQ : ∀ k, Q k → if more then q ≤ k else k = q) : DeadT M b T Q c.p := by
  unfold good at h
  split at h
  · unfold deadF at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1,h4,g⟩ := h
    rw [startF_eq] at h1
    exact dead_good h0 hb h1 (srch_ok (envR_ok b T 0 0 0) 1000 _ _ _ _ (ble_t.mp h4) g) Q
  · simp only [Bool.and_eq_true] at h
    obtain ⟨a,g,l,r⟩ := h
    have H := headF_ok a
    refine dead_ofT hb (closed_of H (gapF_ok g) (srch_ok (envL_ok b _ _ _) 1000 _ _ _ _ (by decide) l) ?_) Q hQ
    rcases or_t.mp r with r|r
    · exact Or.inl (beq_t.mp r)
    · exact Or.inr (srch_ok (envR_ok b T _ _ _) 1000 _ _ _ _ H.hy r)
theorem cat_ok {P : List Nat → Prop} {A B : List (List Nat)} (a : ∀ l ∈ A, P l) (b : ∀ l ∈ B, P l) : ∀ l ∈ A ++ B, P l := by
  intro l hl
  exact (List.mem_append.mp hl).elim (a l) (b l)

end N7.Fast
