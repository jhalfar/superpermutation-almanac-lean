import Gap

/-! A certificate rules out its path. -/
namespace N7
open SuperpermLowerBounds Hunter PreimageChain IntervalBound
set_option exponentiation.threshold 40000
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

noncomputable section
def sumP (PR : Nat) (n : Nat) : Nat := @Nat.rec (fun _ => Nat) 0 (fun i s => Nat.add (pr PR i) s) n
end

theorem sumP_eq (PR n : Nat) : (sumP PR n : Int) = ((List.range n).map fun i => (pr PR i : Int)).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ← ih]
    change ((pr PR n + sumP PR n : Nat) : Int) = _
    simp; ring

theorem follows_of_chain {x : R} {t : List R} (h : List.IsChain (fun x y => edge x y = 3) (x::t)) : Follows fwd x t := by
  induction t generalizing x with
  | nil => trivial
  | cons y s ih =>
    rw [List.isChain_cons_cons] at h
    exact ⟨h.1, ih h.2⟩
theorem follows_back {x : R} {t : List R} (h : List.IsChain (fun x y => edge y x = 3) (x::t)) : Follows bwd x t := by
  induction t generalizing x with
  | nil => trivial
  | cons y s ih =>
    rw [List.isChain_cons_cons] at h
    exact ⟨h.1, ih h.2⟩

theorem chain_of_seams {L : List R} (h : ∀ t ∈ seams edge L, t = 3) :
    List.IsChain (fun x y => edge x y = 3) L := by
  induction L with
  | nil => simp
  | cons x t ih =>
    cases t with
    | nil => simp
    | cons y s =>
      rw [seams] at h
      rw [List.isChain_cons_cons]
      exact ⟨h _ (by simp), ih (fun z hz => h z (by simp [hz]))⟩

theorem entries_perm {A B : List R} (h : A.Perm B) : (rowsEntries A).Perm (rowsEntries B) := h.flatMap_right _
theorem entries_sub {A B : List R} (h : A.Sublist B) : (rowsEntries A).Sublist (rowsEntries B) := h.flatMap _
theorem apart_symm {a b : Vtx 7} (h : apart a b) : apart b a := fun k => h k.symm

theorem few_rows {L : List R} (lens : ∀ x ∈ L, 1 ≤ x.len ∧ x.len ≤ 6) (pw : (rowsEntries L).Pairwise apart) : L.length ≤ 720 := by
  have a : L.length ≤ (rowsEntries L).length := by
    clear pw
    induction L with
    | nil => simp
    | cons x t ih =>
      have := ih fun y hy => lens y (by simp [hy])
      have := (lens x (by simp)).1
      have e : (rowsEntries (x::t)).length = x.len + (rowsEntries t).length := by simp [rowsEntries, NRow.entries]
      rw [e, List.length_cons]; omega
  have nd : ((rowsEntries L).map cl).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact pw.imp fun h => cl_ne h
  have sub : (rowsEntries L).map cl ⊆ List.range 720 := by
    intro c hc
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hc
    exact List.mem_range.mpr (cl_lt v)
  have := (nd.subperm sub).length_le
  simp only [List.length_map, List.length_range] at this
  omega

theorem plain_bounds {b : Nat} (hb : b ≤ 100) {L : List R} (lens : ∀ x ∈ L, 1 ≤ x.len ∧ x.len ≤ 6) :
    total' (plain 50 b) L ≤ 50 * L.length ∧ -(500 * L.length : Int) ≤ total' (plain 50 b) L := by
  induction L with
  | nil => simp [total']
  | cons x t ih =>
    have i := ih fun y hy => lens y (by simp [hy])
    have c : total' (plain 50 b) (x::t) = plain 50 b x + total' (plain 50 b) t := by simp [total']
    have hx := lens x (by simp)
    rw [c, plain_step b x hx, List.length_cons]
    have : b * (5 - (x.len-1)) ≤ 100 * 5 := Nat.mul_le_mul hb (by omega)
    push_cast
    omega

/-- the counter of the search to the right -/
theorem uokR {PR kap G b T : Nat} (L : List R) {u : Nat} (lens : ∀ x ∈ L, 1 ≤ x.len ∧ x.len ≤ 6)
    (pos : ∀ a c, L = a ++ c → a ≠ [] → 0 < (u:Int) + total' (plain 50 b) a)
    (small : ∀ a c, L = a ++ c → (u:Int) + total' (plain 50 b) a + 50 < 2^20)
    (big : (T:Int) ≤ u + total' (plain 50 b) L) : Uok (ruleR PR kap G b T) u L := by
  induction L generalizing u with
  | nil =>
    simp only [total', List.map_nil, List.sum_nil] at big
    exact decide_eq_true (by omega)
  | cons x t ih =>
    have hx := lens x (by simp)
    have c : ∀ a, total' (plain 50 b) (x::a) = plain 50 b x + total' (plain 50 b) a := by intro a; simp [total']
    have p := pos [x] t rfl (by simp)
    have s := small [] (x::t) rfl
    rw [total_one, plain_step b x hx] at p
    simp only [total', List.map_nil, List.sum_nil] at s
    have e : ((u + 50 - b * (5 - (x.len-1)) : Nat) : Int) = u + plain 50 b x := by
      rw [plain_step b x hx]; omega
    refine ⟨decide_eq_true ⟨by omega, by norm_num at s ⊢; omega⟩, ?_⟩
    change Uok _ (u + 50 - b * (5 - (x.len-1))) t
    refine ih (fun y hy => lens y (by simp [hy])) ?_ ?_ ?_
    · intro a d hd ne
      have := pos (x::a) d (by rw [hd]; rfl) (by simp)
      rw [c] at this; rw [e]; linarith
    · intro a d hd
      have := small (x::a) d (by rw [hd]; rfl)
      rw [c] at this; rw [e]; linarith
    · rw [c] at big; rw [e]; linarith

/-- the counter of the search to the left: minus the plain sum -/
theorem uokL {PR kap G b : Nat} (L : List R) {u : Nat} (lens : ∀ x ∈ L, 1 ≤ x.len ∧ x.len ≤ 6)
    (neg : ∀ a c, L = a ++ c → total' (plain 50 b) a ≤ u)
    (small : ∀ a c, L = a ++ c → (u:Int) - total' (plain 50 b) a + 5000 < 2^20) (hb : b ≤ 1000) : Uok (ruleL PR kap G b) u L := by
  induction L generalizing u with
  | nil => rfl
  | cons x t ih =>
    have hx := lens x (by simp)
    have c : ∀ a, total' (plain 50 b) (x::a) = plain 50 b x + total' (plain 50 b) a := by intro a; simp [total']
    have p := neg [x] t rfl
    have s := small [] (x::t) rfl
    rw [total_one, plain_step b x hx] at p
    simp only [total', List.map_nil, List.sum_nil] at s
    have : b * (5 - (x.len-1)) ≤ 1000 * 5 := Nat.mul_le_mul hb (by omega)
    have e : ((u + b * (5 - (x.len-1)) - 50 : Nat) : Int) = u - plain 50 b x := by
      rw [plain_step b x hx]; omega
    refine ⟨decide_eq_true ⟨by omega, by norm_num at s ⊢; omega⟩, ?_⟩
    change Uok _ (u + b * (5 - (x.len-1)) - 50) t
    refine ih (fun y hy => lens y (by simp [hy])) ?_ ?_
    · intro a d hd
      have := neg (x::a) d (by rw [hd]; rfl)
      rw [c] at this; rw [e]; linarith
    · intro a d hd
      have := small (x::a) d (by rw [hd]; rfl)
      rw [c] at this; rw [e]; linarith

/-- everything a certificate checks -/
structure Closed (M b T q : Nat) (more : Bool) (p : List Nat) (PR kap G L U u y W z : Nat) : Prop where
  path : chkS b PR U u y p = true
  sum : sumP PR 720 = W
  hk : kap ≤ 4000
  hG : G ≤ 4000
  hL : L ≤ G
  hU : U < 2^720
  q1 : 1 ≤ q
  /-- the balance -/
  bal : kap * M + L + (q-1) * G + G + 1 ≤ W + kap * (q + (p.length+1)) + z
  cap : z + G ≤ 8191
  up : more = true → G ≤ kap
  gap : ∀ r < 840, RingOK PR kap G U r
  left : Good NB (ruleL PR kap G b) ⟨U,0,G-L,0⟩
  right : z = 0 ∨ Good NF (ruleR PR kap G b T) ⟨U,u,z,y⟩

theorem dead_of {M b T q : Nat} {more : Bool} {p : List Nat} {PR kap G L U u y W z : Nat} (hb : b ≤ 100)
    (h : Closed M b T q more p PR kap G L U u y W z) (Q : Nat → Prop)
    (hQ : ∀ k, Q k → if more then q ≤ k else k = q)
    (hT : ∀ k, Q k → ∀ t : Int, 720 * b + (6*b-50) * ((k:Int) - M) ≤ k * t → (T:Int) ≤ t) : Dead M b Q p := by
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
  have goal : (T:Int) ≤ total' (plain 50 b) (P₀ ++ E) := hT _ hq _ st.big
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

end N7
