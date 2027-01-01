import Sound

/-! From the evaluations to the bound. -/
namespace N7
open SuperpermLowerBounds Hunter PreimageChain IntervalBound
set_option exponentiation.threshold 40000
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

noncomputable section
def codeS (U u z y : Nat) : Nat :=
  Nat.add (Nat.mul U (nat_lit 281474976710656)) (Nat.add (Nat.mul u (nat_lit 268435456)) (Nat.add (Nat.mul (Nat.sub 8191 z) 8192) y))
/-- a part of the search to the left -/
def leftC (b PR kap G U z : Nat) (path : List Nat) (m : Nat) : Bool :=
  ev (Nat.mul b cH) fun A => ev (cP kap A) fun P => ev (Nat.mul 50 cE) fun D => ev (cC kap G) fun C =>
    nodeP (xK trB PR P D) (xC trB PR C) (xM trB) (fL b) path m 1000 (codeS U 0 z 0)
/-- a part of the search to the right -/
def rightC (b T PR kap G U u z y : Nat) (path : List Nat) (m : Nat) : Bool :=
  ev (Nat.mul 50 cE) fun A => ev (cP kap A) fun P => ev (Nat.mul b cH) fun D => ev (cC kap G) fun C =>
    nodeP (xK trF PR P D) (xC trF PR C) (xM trF) (fR b T) path m 1000 (codeS U u z y)
/-- the numbers of a certificate -/
def headC (M b q : Nat) (more : Bool) (p : List Nat) (PR kap G L U u y W z : Nat) : Bool :=
  and (chkS b PR U u y p) (and (Nat.beq (sumP PR 720) W) (and (Nat.ble kap 4000) (and (Nat.ble G 4000) (and (Nat.ble L G)
    (and (Nat.ble (Nat.succ U) (Nat.pow 2 720)) (and (Nat.ble 1 q) (and (Nat.ble (Nat.add z G) 8191) (and (or more.not (Nat.ble G kap))
      (and (Nat.ble (Nat.succ u) (Nat.pow 2 20)) (and (Nat.ble (Nat.succ y) 5040)
      (Nat.ble (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul kap M) L) (Nat.mul (Nat.sub q 1) G)) G) 1)
        (Nat.add (Nat.add W (Nat.mul kap (Nat.add q (Nat.add p.length 1)))) z))))))))))))
/-- a small certificate, all at once -/
def smallC (M b T q : Nat) (more : Bool) (p : List Nat) (PR kap G L U u y W z : Nat) : Bool :=
  and (headC M b q more p PR kap G L U u y W z) (and (gapC PR kap G U 0 840) (and (leftC b PR kap G U (Nat.sub G L) [] (nat_lit 2147483647))
    (or (Nat.beq z 0) (rightC b T PR kap G U u z y [] (nat_lit 2147483647)))))

/-- do the parts cover the whole search? -/
def partsC (B : Nat) (ps : List (List Nat × Nat)) : Bool :=
  and (ps.any fun a => a.1.isEmpty) (ps.all fun a => and (Nat.ble a.1.length B) (and (Nat.testBit a.2 30)
    (all (fun i => or (Nat.testBit a.2 i) (ps.any fun c => decide (c.1 = a.1 ++ [i]))) 30)))
def covS (b T n : Nat) (L : List (List Nat)) : Bool :=
  ev (mk (NF.bl 0) 5) fun U => ev (NF.ls 0 5) fun y => cov b T n L U 50 y
end

theorem fa_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := by simp
theorem fa_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (h : P a) (t : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · exact h
  · exact t x hx
theorem fa_cat {α : Type} {P : α → Prop} {a l : List α} (h : ∀ x ∈ a, P x) (t : ∀ x ∈ l, P x) : ∀ x ∈ a ++ l, P x := by
  intro x hx
  rcases List.mem_append.mp hx with hx|hx
  · exact h x hx
  · exact t x hx

theorem parts_ok {N : Net} {r : Rule} {KK CC MM : Nat → Nat} {flt : Nat → Nat → Nat} (su : Abs N r KK CC MM flt) {n B : Nat}
    {ps : List (List Nat × Nat)} {s : State} (h : s.Fits) (c : partsC B ps = true)
    (yes : ∀ a ∈ ps, nodeP KK CC MM flt a.1 a.2 n s.code = true) : Good N r s := by
  obtain ⟨c0,c1⟩ := and_t.mp c
  have key : ∀ d p, B + 1 ≤ p.length + d → (∃ m, (p,m) ∈ ps) → Along N r s p → Good N r (after N r s p) := by
    intro d
    induction d with
    | zero =>
      intro p hp ⟨m,hm⟩ _
      have := ble_t.mp (and_t.mp (List.all_eq_true.mp c1 _ hm)).1
      dsimp only at this
      omega
    | succ d ih =>
      intro p hp ⟨m,hm⟩ al
      have q := and_t.mp (and_t.mp (List.all_eq_true.mp c1 _ hm)).2
      dsimp only at q
      obtain ⟨top,q⟩ := q
      let kids := (List.range 30).filter fun i => ps.any fun c => decide (c.1 = p ++ [i])
      refine good_split su h (yes _ hm) kids ?_ top ?_ al
      · refine all_intro fun i hi => ?_
        by_cases e : i = 30
        · subst e; exact or_t.mpr (Or.inl top)
        rcases or_t.mp (all_ok q i (by omega)) with a|a
        · exact or_t.mpr (Or.inl a)
        · refine or_t.mpr (Or.inr (List.any_eq_true.mpr ⟨i,?_,beq_t.mpr rfl⟩))
          exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),a⟩
      · intro i hi al'
        have := (List.mem_filter.mp hi).2
        obtain ⟨c,hc,e⟩ := List.any_eq_true.mp this
        have e := of_decide_eq_true e
        exact ih _ (by rw [List.length_append, List.length_singleton]; omega) ⟨c.2,by rw [← e]; exact hc⟩ al'
  obtain ⟨a,ha,e⟩ := List.any_eq_true.mp c0
  have e := List.isEmpty_iff.mp e
  exact key (B+1) [] (by simp) ⟨a.2,by rw [← e]; exact ha⟩ trivial

theorem one_part : partsC 0 [([],2147483647)] = true := by decide +kernel

theorem codeS_eq (U u z y : Nat) : codeS U u z y = (⟨U,u,z,y⟩ : State).code := by
  change U * 281474976710656 + (u * 268435456 + ((8191 - z) * 8192 + y)) = _
  unfold State.code
  norm_num
  omega

theorem left_ok {b PR kap G U z B : Nat} (hk : kap ≤ 4000) (hG : G ≤ 4000) (h0 : 0 < b) (hb : b ≤ 1000) (hU : U < 2^720) (hz : z ≤ 8191)
    {ps : List (List Nat × Nat)} (c : partsC B ps = true) (yes : ∀ a ∈ ps, leftC b PR kap G U z a.1 a.2 = true) :
    Good NB (ruleL PR kap G b) ⟨U,0,z,0⟩ := by
  refine parts_ok (n := 1000) (setL (PR := PR) hk hG h0 hb).abs (fits_mk hU z20 hz (by decide)) c ?_
  intro a ha
  have y := yes a ha
  unfold leftC at y
  rw [ev_eq, ev_eq, ev_eq, ev_eq, codeS_eq] at y
  exact y

theorem right_ok {b T PR kap G U u z y B : Nat} (hk : kap ≤ 4000) (hG : G ≤ 4000) (h0 : 0 < b) (hb : b ≤ 1000) (hU : U < 2^720)
    (hu : u < 2^20) (hz : z ≤ 8191) (hy : y < 5040)
    {ps : List (List Nat × Nat)} (c : partsC B ps = true) (yes : ∀ a ∈ ps, rightC b T PR kap G U u z y a.1 a.2 = true) :
    Good NF (ruleR PR kap G b T) ⟨U,u,z,y⟩ := by
  refine parts_ok (n := 1000) (setR (PR := PR) hk hG h0 hb).abs (fits_mk hU hu hz hy) c ?_
  intro a ha
  have y := yes a ha
  unfold rightC at y
  rw [ev_eq, ev_eq, ev_eq, ev_eq, codeS_eq] at y
  exact y

/-- a place of a ring done in parts -/
theorem place_ok {PR kap G U r j B : Nat} (hk : kap ≤ 4000) (hG : G ≤ 4000) (hU : U < 2^720) (hr : r < 840) (hj : j < 6)
    {ps : List (List Nat × Nat)} (c : partsC B ps = true) (yes : ∀ a ∈ ps, gapP PR kap G U r j a.1 a.2 = true) 
    (big : kap < rP PR r) (dis : U &&& rm r = 0) : Good NF (ruleN PR kap G) (rS U kap (rP PR r) r j) :=
  parts_ok (n := 1000) (setN (PR := PR) hk hG).abs (rS_fits hr hj hU dis) c fun a ha => gapP_eq (yes a ha) big

structure Head (M b q : Nat) (more : Bool) (p : List Nat) (PR kap G L U u y W z : Nat) : Prop where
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
  hu : u < 2^20
  hy : y < 5040

theorem head_ok {M b q : Nat} {more : Bool} {p : List Nat} {PR kap G L U u y W z : Nat} (h : headC M b q more p PR kap G L U u y W z = true) :
    Head M b q more p PR kap G L U u y W z := by
  unfold headC at h
  obtain ⟨a1,h⟩ := and_t.mp h
  obtain ⟨a2,h⟩ := and_t.mp h
  obtain ⟨a3,h⟩ := and_t.mp h
  obtain ⟨a4,h⟩ := and_t.mp h
  obtain ⟨a5,h⟩ := and_t.mp h
  obtain ⟨a6,h⟩ := and_t.mp h
  obtain ⟨a7,h⟩ := and_t.mp h
  obtain ⟨a8,h⟩ := and_t.mp h
  obtain ⟨a9,h⟩ := and_t.mp h
  obtain ⟨b1,h⟩ := and_t.mp h
  obtain ⟨b2,h⟩ := and_t.mp h
  refine ⟨a1,beq_t.mp a2,ble_t.mp a3,ble_t.mp a4,ble_t.mp a5,ble_t.mp a6,ble_t.mp a7,ble_t.mp h,ble_t.mp a8,?_,ble_t.mp b1,ble_t.mp b2⟩
  intro m
  subst m
  exact ble_t.mp a9

theorem closed_of {M b T q : Nat} {more : Bool} {p : List Nat} {PR kap G L U u y W z : Nat} (h : Head M b q more p PR kap G L U u y W z)
    (gap : ∀ r < 840, RingOK PR kap G U r) (left : Good NB (ruleL PR kap G b) ⟨U,0,G-L,0⟩)
    (right : z = 0 ∨ Good NF (ruleR PR kap G b T) ⟨U,u,z,y⟩) : Closed M b T q more p PR kap G L U u y W z :=
  ⟨h.path,h.sum,h.hk,h.hG,h.hL,h.hU,h.q1,h.bal,h.cap,h.up,gap,left,right⟩

theorem small_ok {M b T q : Nat} {more : Bool} {p : List Nat} {PR kap G L U u y W z : Nat} (h0 : 0 < b) (hb : b ≤ 100)
    (h : smallC M b T q more p PR kap G L U u y W z = true) : Closed M b T q more p PR kap G L U u y W z := by
  unfold smallC at h
  obtain ⟨a,h⟩ := and_t.mp h
  obtain ⟨g,h⟩ := and_t.mp h
  obtain ⟨l,h⟩ := and_t.mp h
  have H := head_ok a
  have hG := H.hG
  have hb' : b ≤ 1000 := by omega
  refine closed_of H (fun r hr => gapC_ok H.hk H.hG H.hU (by decide) g r (Nat.zero_le _) (by omega)) ?_ ?_
  · exact left_ok H.hk H.hG h0 hb' H.hU (by omega) one_part (fa_cons l fa_nil)
  · rcases or_t.mp h with h|h
    · exact Or.inl (beq_t.mp h)
    · exact Or.inr (right_ok H.hk H.hG h0 hb' H.hU H.hu (by have := H.cap; omega) H.hy one_part (fa_cons h fa_nil))

theorem no_chains {M b T n : Nat} {L : List (List Nat)} {Q : Nat → Prop} (hb : 50 < b) (c : covS b T n L = true)
    (pos : ∀ k, Q k → 0 < 720 * (b:Int) + (6*b-50) * ((k:Int) - M))
    (hT : ∀ k, Q k → ∀ t : Int, 720 * (b:Int) + (6*b-50) * ((k:Int) - M) ≤ k * t → (T:Int) ≤ t)
    (dead : ∀ l ∈ L, Dead M b Q l) (F : List (List R)) (h : Counter M F reps) : ¬ Q F.length := by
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
  unfold covS at c
  rw [ev_eq, ev_eq] at c
  rw [← len] at st hq
  obtain ⟨l,hl,s,E',rfl,enc⟩ := cov_ok n (inv0 b) c lens pw ch
    (fun a c e ne => st.up (row0 :: a) c (by rw [e]; rfl) (by simp)) (hT _ hq _ (by
      have := st.big
      exact this))
  refine dead l hl K pre s E' hK hq ?_ enc
  exact st

/-- the bound with `M` seams from the lists for one chain and for more -/
theorem bound {D b n₁ n₂ T₁ T₂ : Nat} {L₁ L₂ : List (List Nat)} (hb : 50 < b)
    (c₁ : covS b T₁ n₁ L₁ = true) (c₂ : covS b T₂ n₂ L₂ = true)
    (d₁ : ∀ l ∈ L₁, Dead (121+D) b (fun k => k = 1) l) (d₂ : ∀ l ∈ L₂, Dead (121+D) b (fun k => 2 ≤ k) l)
    (e₁ : (T₁:Int) + (6*b-50) * (120+D) = 720 * b) (e₂ : 1 ≤ T₁) (e₃ : T₂ + 50 = 6*b) (e₄ : (6*b-50) * (121+D) ≤ (720:Int) * b) (e₅ : D ≤ 22)
    (word : List (Fin 7)) (covers : SuperpermutationBounds.Covers word) : 5885 + D ≤ word.length := by
  refine lower_conditional D reps reps_apart reps_len reps_cover ?_ word covers
  intro F h
  have kb : (0:Int) < 6*b-50 := by omega
  have one : ¬ F.length = 1 := no_chains hb c₁ (by
    intro k hk; subst hk; push_cast; push_cast at e₁; linarith) (by
    intro k hk t ht; subst hk; push_cast at ht e₁; linarith) d₁ F h
  have more : ¬ 2 ≤ F.length := no_chains hb c₂ (by
    intro k hk
    push_cast at e₄ ⊢
    have : (2:Int) ≤ k := by exact_mod_cast hk
    nlinarith) (by
    intro k hk t ht
    push_cast at e₄ ht
    have : (2:Int) ≤ k := by exact_mod_cast hk
    have e : (T₂:Int) = 6*b-50 := by omega
    rw [e]
    by_contra! lt
    nlinarith) d₂ F h
  have none : F.length = 0 := by omega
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

end N7
