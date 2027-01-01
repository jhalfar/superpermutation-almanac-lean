import FastOK

/-!
Chains that END at a beginning whose plain sum has already reached the target, and a cover check that asks for them.
`dead_end` is `dead_of` of `Sound` for an empty continuation: its value is zero, so `z ≤ G` takes the place of the search to the right.
Modified from Bruno Bucciotti's `Sound.lean`, `Close.lean`, `Cert.lean` and `Fin.lean` (MIT License, see NOTICE.md).
-/
namespace N7
open SuperpermLowerBounds Hunter PreimageChain IntervalBound
set_option exponentiation.threshold 40000
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-- No counter-example has a chief chain that is exactly `p` after its last minimum. -/
def DeadE (M b : Nat) (Q : Nat → Prop) (p : List Nat) : Prop :=
  ∀ K pre s E, E = [] → Counter M K reps → Q K.length →
    Fast.StartT K b 0 pre (row0 :: (s ++ E)) → Enc (NF.ls 0 5) p s → False

structure ClosedE (M b q : Nat) (more : Bool) (p : List Nat) (PR kap G L U u y W z : Nat) : Prop where
  path : chkS b PR U u y p = true
  sum : sumP PR 720 = W
  hk : kap ≤ 4000
  hG : G ≤ 4000
  hL : L ≤ G
  hU : U < 2^720
  q1 : 1 ≤ q
  bal : kap * M + L + (q-1) * G + G + 1 ≤ W + kap * (q + (p.length+1)) + z
  cap : z + G ≤ 8191
  up : more = true → G ≤ kap
  gap : ∀ r < 840, RingOK PR kap G U r
  left : Good NB (ruleL PR kap G b) ⟨U,0,G-L,0⟩
  empty : z ≤ G

theorem dead_end {M b q : Nat} {more : Bool} {p : List Nat} {PR kap G L U u y W z : Nat} (hb : b ≤ 100)
    (h : ClosedE M b q more p PR kap G L U u y W z) (Q : Nat → Prop)
    (hQ : ∀ k, Q k → if more then q ≤ k else k = q) : DeadE M b Q p := by
  intro K pre s E nil cn hq st enc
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
  have right : z ≠ 0 → (z:Int) + total' sc E ≤ G := by
    intro _
    rw [nil]
    have := h.empty
    simp only [total', List.map_nil, List.sum_nil, add_zero]
    exact_mod_cast this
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

noncomputable section
/-- `cov` with a second list: the chains that end where the sum has reached the target -/
def covE (b T : Nat) : Nat → List (List Nat) → List (List Nat) → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _ => false
  | n+1, L, E, U, u, y =>
    or (L.any fun l => l.isEmpty) (and (or (Nat.ble (Nat.succ u) T) (E.any fun l => l.isEmpty))
      (all (fun i => ev (Nat.div i 6) fun k => ev (Nat.mod i 6) fun e => ev (NF.sc y k) fun x => ev (mk (NF.bl x) e) fun m =>
        or (Nat.beq (Nat.land U m) 0 |>.not) (or (Nat.ble (Nat.add u 50) (Nat.mul b (Nat.sub 5 e)))
          (covE b T n (L.filterMap fun l => match l with | [] => none | j::t => if Nat.beq i j then some t else none)
            (E.filterMap fun l => match l with | [] => none | j::t => if Nat.beq i j then some t else none)
            (Nat.add U m) (Nat.sub (Nat.add u 50) (Nat.mul b (Nat.sub 5 e))) (NF.ls x e)))) 30))
end

theorem pick_mem {i : Nat} {L : List (List Nat)} {l : List Nat}
    (h : l ∈ L.filterMap fun l => match l with | [] => none | j::t => if Nat.beq i j then some t else none) : i::l ∈ L := by
  obtain ⟨l',hl',m⟩ := List.mem_filterMap.mp h
  cases l' with
  | nil => simp at m
  | cons j r =>
    by_cases ej : Nat.beq i j = true
    · simp only [ej, if_true, Option.some.injEq] at m
      have ej := beq_t.mp ej
      subst ej; subst m
      exact hl'
    · simp [ej] at m

theorem covE_ok {b T : Nat} (n : Nat) {L D : List (List Nat)} {t E : List R} {U u y : Nat} (h : PInv b t U u y)
    (yes : covE b T n L D U u y = true)
    (lens : ∀ x ∈ E, 1 ≤ x.len ∧ x.len ≤ 6) (pw : (rowsEntries (t ++ E)).Pairwise apart)
    (ch : List.IsChain (fun x y => edge x y = 3) (t ++ E))
    (pos : ∀ a c, E = a ++ c → a ≠ [] → 0 < total' (plain 50 b) (t ++ a)) (big : (T:Int) ≤ total' (plain 50 b) (t ++ E)) :
    (∃ l ∈ L, ∃ s E', E = s ++ E' ∧ Enc y l s) ∨ ∃ l ∈ D, Enc y l E := by
  induction n generalizing L D t E U u y with
  | zero => simp [covE] at yes
  | succ n ih =>
    unfold covE at yes
    rcases or_t.mp yes with q|q
    · obtain ⟨l,hl,q⟩ := List.any_eq_true.mp q
      rw [List.isEmpty_iff.mp q] at hl
      exact Or.inl ⟨[],hl,[],E,rfl,trivial⟩
    obtain ⟨less,q⟩ := and_t.mp q
    cases E with
    | nil =>
      rcases or_t.mp less with less|less
      · have less := ble_t.mp less
        rw [List.append_nil, ← h.sum] at big
        have : u < T := less
        omega
      · obtain ⟨l,hl,q⟩ := List.any_eq_true.mp less
        rw [List.isEmpty_iff.mp q] at hl
        exact Or.inr ⟨[],hl,trivial⟩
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
      rcases ih (t := t ++ [x]) (E := E) st.2.2 q (fun w hw => lens w (by simp [hw])) pw'
        (by simpa using ch) (by
          intro a c hac ne
          have := pos (x::a) c (by rw [hac]; rfl) (by simp)
          simpa using this) (by simpa using big) with ⟨l,hl,s,E',hs,he⟩|⟨l,hl,he⟩
      · exact Or.inl ⟨_,pick_mem hl,x::s,E',by rw [hs]; rfl,hi,e1,e2,by rw [← ls]; exact he⟩
      · exact Or.inr ⟨_,pick_mem hl,hi,e1,e2,by rw [← ls]; exact he⟩

/-- no counter-example with a number of chains in `Q`: `no_chains` of `Fin` with the two lists -/
theorem no_chainsE {M b T n : Nat} {L D : List (List Nat)} {Q : Nat → Prop} (hb : 50 < b)
    (c : covE b T n L D (mk (NF.bl 0) 5) 50 (NF.ls 0 5) = true)
    (pos : ∀ k, Q k → 0 < 720 * (b:Int) + (6*b-50) * ((k:Int) - M))
    (hT : ∀ k, Q k → ∀ t : Int, 720 * (b:Int) + (6*b-50) * ((k:Int) - M) ≤ k * t → (T:Int) ≤ t)
    (dead : ∀ l ∈ L, Dead M b Q l) (ends : ∀ l ∈ D, DeadE M b Q l) (F : List (List R)) (h : Counter M F reps) : ¬ Q F.length := by
  intro hq
  obtain ⟨K,pre,P,hK,len,st⟩ := start_exists reps_apart reps_cover reps_len h (A := 50) (B := b) (by decide) (by omega) (pos _ hq)
  obtain ⟨E,rfl⟩ := st.head
  obtain ⟨X,Y,e⟩ := st.mem
  have mem : pre ++ (row0 :: E) ∈ K := by rw [e]; simp [row0]
  have ch : List.IsChain (fun x y => edge x y = 3) (row0 :: E) := (chain_of_seams (hK.links _ mem).2).right_of_append
  have lens : ∀ x ∈ E, 1 ≤ x.len ∧ x.len ≤ 6 := fun x hx =>
    hK.lens x (List.mem_flatten.mpr ⟨_,mem,by simp [hx]⟩)
  have pw : (rowsEntries (row0 :: E)).Pairwise apart := by
    refine hK.distinct.sublist (entries_sub ?_)
    refine List.Sublist.trans ?_ (List.sublist_flatten_of_mem mem)
    exact List.sublist_append_right _ _
  rw [← len] at st hq
  rcases covE_ok n (inv0 b) c lens pw ch
    (fun a c e ne => st.up (row0 :: a) c (by rw [e]; rfl) (by simp)) (hT _ hq _ (by
      have := st.big
      exact this)) with ⟨l,hl,s,E',rfl,enc⟩|⟨l,hl,enc⟩
  · exact dead l hl K pre s E' hK hq st enc
  · exact ends l hl K pre E [] rfl hK hq (by
      rw [List.append_nil]
      exact ⟨st.mem,st.head,st.up,st.down,by
        have := st.up _ [] (List.append_nil _).symm (by simp)
        exact_mod_cast this.le⟩) enc

/-- the bound when every number of chains is excluded -/
theorem bound3 {D : Nat} (e₅ : D ≤ 22) (no : ∀ F : List (List R), Counter (121+D) F reps → ¬ 1 ≤ F.length)
    (word : List (Fin 7)) (covers : SuperpermutationBounds.Covers word) : 5885 + D ≤ word.length := by
  refine lower_conditional D reps reps_apart reps_len reps_cover ?_ word covers
  intro F h
  have none : F.length = 0 := by have := no F h; omega
  have ne : F = [] := List.length_eq_zero_iff.mp none
  subst ne
  have v := h.value 50 51 (fun _ => 0) (fun _ _ _ => rfl) (by
    refine ⟨by omega,?_,?_⟩
    · intro x hx
      have hx : (x.len:Int) ≤ 5 := by exact_mod_cast hx
      simp only [worth, List.map_const', List.sum_replicate, smul_zero, add_zero]
      nlinarith
    · intro x y hx
      have hx : (x.len:Int) + y.len ≤ 5 := by exact_mod_cast hx.1
      simp only [worth, List.map_const', List.sum_replicate, smul_zero, add_zero]
      nlinarith)
  simp [total, useCount] at v
  have : (D:Int) ≤ 22 := by exact_mod_cast e₅
  omega

theorem dead_sub {M b : Nat} {Q Q' : Nat → Prop} {p : List Nat} (h : Dead M b Q p) (s : ∀ k, Q' k → Q k) : Dead M b Q' p :=
  fun K pre t E c q => h K pre t E c (s _ q)

namespace Fast
theorem covEC_eq (b T n : Nat) (L E : List (List Nat)) (U u y : Nat) : covEC b T n L E U u y = covE b T n L E U u y := by
  induction n generalizing L E U u y with
  | zero => rfl
  | succ n ih =>
    unfold covEC covE
    rw [allN_eq]
    simp only [ev_eq, ih, mkC_eq, blC_eq, lsC_eq, scC_eq]
    rfl

theorem coverE_ok {b T n : Nat} {L E : List (List Nat)} (h : coverE b T n L E = true) :
    covE b T n L E (mk (NF.bl 0) 5) 50 (NF.ls 0 5) = true := by
  unfold coverE at h
  rwa [covEC_eq, mkC_eq, blC_eq, lsC_eq] at h

end Fast
end N7
