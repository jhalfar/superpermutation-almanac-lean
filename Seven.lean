import FastB
import Search7

/-!
Chains whose ends stay open. Each of the `q` chains has a plain sum below `T`, or it ends along a path of a short list (the family), and then
its sum is at most the sum along this path. Together the sums have a lower bound. The paths in the family give pairwise disjoint images under
renaming of the letters, and a search (`few` in `Search7.lean`) shows that no such set of images has sums that are large enough.
The cut of a chain at its last minimum follows Bruno Bucciotti's `Close.lean` and `Fin.lean` (MIT License, see NOTICE.md).
-/
namespace N7
open SuperpermLowerBounds Hunter PreimageChain IntervalBound
set_option exponentiation.threshold 40000
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-- the word after the word `l` through link `j` -/
def wordOn : Nat → List ℕ → List ℕ
  | 0, [a,b,c,d,e,f,g] => [c,d,e,f,a,g,b]
  | 1, [a,b,c,d,e,f,g] => [c,d,e,f,g,b,a]
  | 2, [a,b,c,d,e,f,g] => [c,d,e,f,a,b,g]
  | 3, [a,b,c,d,e,f,g] => [c,d,e,f,b,g,a]
  | 4, [a,b,c,d,e,f,g] => [c,d,e,f,b,a,g]
  | _, l => l

theorem sc_word (v : Vtx 7) {j : Nat} (hj : j < 5) : Dg (NF.sc (ix v) j) = wordOn j v.val := by
  have h := tF _ (ix_lt v)
  unfold chkF at h
  rw [digs_eq] at h
  have h := (and_t.mp (and_t.mp h).2).1
  simp only [and_t] at h
  obtain ⟨h0,h1,h2,h3,h4⟩ := h
  have l := dg_lt (ix v)
  rw [seven v]
  interval_cases j
  · exact is_ok h0 (l _) (l _) (l _) (l _) (l _) (l _) (l _)
  · exact is_ok h1 (l _) (l _) (l _) (l _) (l _) (l _) (l _)
  · exact is_ok h2 (l _) (l _) (l _) (l _) (l _) (l _) (l _)
  · exact is_ok h3 (l _) (l _) (l _) (l _) (l _) (l _) (l _)
  · exact is_ok h4 (l _) (l _) (l _) (l _) (l _) (l _) (l _)

theorem sc_iff (v w : Vtx 7) {j : Nat} (hj : j < 5) : NF.sc (ix v) j = ix w ↔ w.val = wordOn j v.val := by
  rw [← sc_word v hj]
  constructor
  · intro e; rw [e, ix_val]
  · intro e; exact (ix_eq (tabF.sc_lt _ (ix_lt v) j hj) e.symm).symm

theorem wordOn_map (f : ℕ → ℕ) (v : Vtx 7) {j : Nat} (hj : j < 5) : wordOn j (v.val.map f) = (wordOn j v.val).map f := by
  rw [seven v]
  interval_cases j <;> rfl

theorem sc_move (f : Relabelling 7) (v w : Vtx 7) {j : Nat} (hj : j < 5) :
    NF.sc (ix (relabelV f v)) j = ix (relabelV f w) ↔ NF.sc (ix v) j = ix w := by
  rw [sc_iff _ _ hj, sc_iff _ _ hj, relabelV_val, relabelV_val, wordOn_map _ _ hj]
  exact (List.map_injective_iff.mpr f.inj).eq_iff

theorem last_move (f : Relabelling 7) (x : R) : (renameRow f x).lastEntry = relabelV f x.lastEntry := by
  simp only [NRow.lastEntry, renameRow, move_iter]

theorem enc_move (f : Relabelling 7) (l : List Nat) {v : Vtx 7} {s : List R} :
    Enc (ix (relabelV f v)) l (s.map (renameRow f)) ↔ Enc (ix v) l s := by
  induction l generalizing v s with
  | nil => cases s <;> exact Iff.rfl
  | cons i l ih =>
    cases s with
    | nil => exact Iff.rfl
    | cons x s =>
      have step : ∀ (y : Nat) (z : R) (t : List R), Enc y (i::l) (z::t) ↔
        (i < 30 ∧ NF.sc y (i/6) = ix z.entry ∧ z.len = i%6+1 ∧ Enc (ix z.lastEntry) l t) := fun _ _ _ => Iff.rfl
      rw [List.map_cons, step, step, last_move, ih]
      constructor
      · rintro ⟨a,b,c,d⟩
        exact ⟨a,(sc_move f v x.entry (by omega)).mp b,c,d⟩
      · rintro ⟨a,b,c,d⟩
        exact ⟨a,(sc_move f v x.entry (by omega)).mpr b,c,d⟩

/-- a chain with a large plain sum, cut at its last minimum and renamed -/
theorem chain_start {M b T : Nat} (hb : 50 ≤ b) (hT : 0 < T) {K : List (List R)} (c : Counter M K reps) {x : List R} (hx : x ∈ K)
    (big : (T:Int) ≤ total' (plain 50 b) x) :
    ∃ (f : Relabelling 7) (pre E : List R) (y : R), x = pre ++ y::E ∧ y.len = 6 ∧ renameRow f y = row0 ∧
      total' (plain 50 b) x ≤ total' (plain 50 b) (y::E) ∧
      Fast.StartT (K.map (List.map (renameRow f))) b T (pre.map (renameRow f)) (row0 :: E.map (renameRow f)) := by
  obtain ⟨u,v,e,le,up,dn⟩ := last_minimum (x.map (plain 50 b))
  obtain ⟨pre,P,rfl,rfl,rfl⟩ := List.map_eq_append_iff.mp e
  have le' : total' (plain 50 b) (pre ++ P) ≤ total' (plain 50 b) P := le
  have up' : ∀ a b', P = a ++ b' → a ≠ [] → 0 < total' (plain 50 b) a := by
    intro a b' hab ne
    exact up (a.map _) (b'.map _) (by rw [hab, List.map_append]) (by simpa using ne)
  cases P with
  | nil => simp only [total', List.map_nil, List.sum_nil] at le' big; omega
  | cons y t =>
    have ly := c.lens y (List.mem_flatten.mpr ⟨_,hx,by simp⟩)
    have full : y.len = 6 := by
      have := up' [y] t rfl (by simp)
      simp only [total', plain, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero] at this
      by_contra! short
      have : (y.len:Int) ≤ 5 := by omega
      nlinarith
    let f := normRelabelling y.entry
    have pl : ∀ L : List R, total' (plain 50 b) (L.map (renameRow f)) = total' (plain 50 b) L := by
      intro L; simp only [total', List.map_map]; rfl
    have y0 : renameRow f y = row0 := by
      unfold renameRow
      rw [relabelV_normRelabelling, full]
      rfl
    have cons : row0 :: t.map (renameRow f) = (y::t).map (renameRow f) := by rw [List.map_cons, y0]
    refine ⟨f,pre,t,y,rfl,full,y0,le',?_,?_,?_,?_,?_⟩
    · obtain ⟨X,Y,e⟩ := List.append_of_mem hx
      exact ⟨X.map (List.map (renameRow f)), Y.map (List.map (renameRow f)), by rw [e, cons]; simp⟩
    · exact ⟨_,rfl⟩
    · intro a b' hab ne
      rw [cons] at hab
      obtain ⟨a',b'',e,rfl,rfl⟩ := List.map_eq_append_iff.mp hab
      rw [pl]
      exact up' a' b'' e (by simpa using ne)
    · intro a b' hab
      obtain ⟨a',b'',e,rfl,rfl⟩ := List.map_eq_append_iff.mp hab
      rw [pl]
      exact dn (a'.map _) (b''.map _) (by rw [e, List.map_append])
    · rw [cons, pl]
      exact le_trans big le'

/-- a chain with the sum `T` or more ends along one of the paths of `S`, when every other path is ruled out -/
theorem each_end {M b T n : Nat} {L D S : List (List Nat)} {Q : Nat → Prop} (hb : 50 ≤ b) (hT : 0 < T)
    (cover : covE b T n L (D ++ S) (mk (NF.bl 0) 5) 50 (NF.ls 0 5) = true)
    (dead : ∀ l ∈ L, Fast.DeadT M b T Q l) (ends : ∀ l ∈ D, DeadE M b Q l) {K : List (List R)} (c : Counter M K reps) (hq : Q K.length)
    {x : List R} (hx : x ∈ K) (big : (T:Int) ≤ total' (plain 50 b) x) :
    ∃ pre y E, ∃ l ∈ S, x = pre ++ y::E ∧ y.len = 6 ∧ Enc (ix y.lastEntry) l E ∧ total' (plain 50 b) x ≤ total' (plain 50 b) (y::E) := by
  obtain ⟨f,pre,E,y,e,ly,y0,le,st⟩ := chain_start hb hT c hx big
  refine ⟨pre,y,E,?_⟩
  have cK : Counter M (K.map (List.map (renameRow f))) reps := counter_rename reps_apart reps_cover c f
  have len : (K.map (List.map (renameRow f))).length = K.length := by simp
  rw [← len] at hq
  obtain ⟨X,Y,h⟩ := st.mem
  have mem : pre.map (renameRow f) ++ (row0 :: E.map (renameRow f)) ∈ K.map (List.map (renameRow f)) := by rw [h]; simp
  have ch : List.IsChain (fun x y => edge x y = 3) (row0 :: E.map (renameRow f)) := (chain_of_seams (cK.links _ mem).2).right_of_append
  have lens : ∀ x ∈ E.map (renameRow f), 1 ≤ x.len ∧ x.len ≤ 6 := fun x hx =>
    cK.lens x (List.mem_flatten.mpr ⟨_,mem,List.mem_append_right _ (List.mem_cons_of_mem _ hx)⟩)
  have pw : (rowsEntries (row0 :: E.map (renameRow f))).Pairwise apart := by
    refine cK.distinct.sublist (entries_sub ?_)
    refine List.Sublist.trans ?_ (List.sublist_flatten_of_mem mem)
    exact List.sublist_append_right _ _
  rcases covE_ok n (inv0 b) cover lens pw ch
    (fun a c e ne => st.up (row0 :: a) c (by rw [e]; rfl) (by simp)) st.big with ⟨l,hl,s,E',hE,enc⟩|⟨l,hl,enc⟩
  · rw [hE] at st
    exact (dead l hl _ _ s E' cK hq st enc).elim
  · rcases List.mem_append.mp hl with hl|hl
    · exact (ends l hl _ _ _ [] rfl cK hq (by rw [List.append_nil]; exact Fast.StartT.zero st) enc).elim
    · refine ⟨l,hl,e,ly,?_,le⟩
      have h0 : NF.ls 0 5 = ix (relabelV f y.lastEntry) := by
        rw [← last_move, y0]
        exact ls_len row0 (by decide) ix0 rfl
      rw [h0] at enc
      exact (enc_move f l).mp enc

namespace Fast
theorem sum_small {k s : Nat} {C : List (Int × Nat)} (len : C.length = k) (small : ∀ c ∈ C, k * c.1 < s) (pos : 0 < s)
    (sum : (s:Int) ≤ (C.map Prod.fst).sum) : False := by
  have h : ∀ D : List (Int × Nat), (∀ c ∈ D, k * c.1 ≤ s - 1) → k * (D.map Prod.fst).sum ≤ D.length * ((s:Int) - 1) := by
    intro D hD
    induction D with
    | nil => simp
    | cons a t ih =>
      have h1 := ih fun c hc => hD c (by simp [hc])
      have h2 := hD a (by simp)
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      push_cast
      linarith
  have g := h C fun c hc => by have := small c hc; omega
  rw [len] at g
  rcases Nat.eq_zero_or_pos k with e|e
  · subst e
    rw [List.length_eq_zero_iff.mp len] at sum
    simp at sum
    omega
  · have : (C.map Prod.fst).sum ≤ (s:Int) - 1 := le_of_mul_le_mul_left g (by exact_mod_cast e)
    omega

theorem noW_pos {T k s : Nat} {L : List (Nat × Nat)} (h : noW T k s L = true) : 0 < s := by
  cases k with
  | zero => simpa [noW] using h
  | succ k =>
    unfold noW at h
    have : (k+1)*(T-1) < s := by simpa using (Bool.and_eq_true_iff.mp h).1
    omega

/-- `C`: the sum of each chain and the blocks of its image -/
theorem noW_ok {T k s : Nat} {L : List (Nat × Nat)} {C : List (Int × Nat)} (h : noW T k s L = true) (len : C.length = k)
    (nz : ∀ p ∈ L, p.2 ≠ 0) (pw : C.Pairwise fun a b => a.2 &&& b.2 = 0)
    (form : ∀ c ∈ C, c.1 < T ∨ ∃ w : Nat, (w,c.2) ∈ L ∧ c.1 ≤ w) (sum : (s:Int) ≤ (C.map Prod.fst).sum) : False := by
  induction k generalizing s L C with
  | zero =>
    rw [List.length_eq_zero_iff.mp len] at sum
    have : 0 < s := by simpa [noW] using h
    simp at sum
    omega
  | succ k ih =>
    unfold noW at h
    obtain ⟨h0,h⟩ := Bool.and_eq_true_iff.mp h
    have h0 : (k+1)*(T-1) < s := by simpa using h0
    have go : ∀ t a : List (Nat × Nat), eachW (noW T k) (k+1) s a t = true → (∀ p ∈ a, (k+1)*p.1 < s) → (∀ p ∈ a ++ t, p.2 ≠ 0) →
        (∀ c ∈ C, c.1 < T ∨ ∃ w : Nat, (w,c.2) ∈ a ++ t ∧ c.1 ≤ w) → False := by
      intro t
      induction t with
      | nil =>
        intro a _ small _ form
        refine sum_small len ?_ (by omega) sum
        intro c hc
        rcases form c hc with e|⟨w,hw,e⟩
        · have q1 : c.1 ≤ ((T-1:Nat):Int) := by omega
          have q2 : (((k+1)*(T-1):Nat):Int) < s := by exact_mod_cast h0
          push_cast at q2 ⊢
          nlinarith
        · have q := small _ (by simpa using hw)
          have q2 : (((k+1)*w:Nat):Int) < s := by exact_mod_cast q
          push_cast at q2 ⊢
          nlinarith
      | cons x t iht =>
        intro a h small nz form
        obtain ⟨w,m⟩ := x
        unfold eachW at h
        by_cases hs : (k+1)*w < s
        · rw [if_pos (by simpa using hs)] at h
          refine iht _ h ?_ ?_ ?_
          · intro p hp
            rcases List.mem_cons.mp hp with e|e
            · rw [e]; exact hs
            · exact small p e
          · intro p hp
            exact nz p (by simp only [List.mem_append, List.mem_cons] at hp ⊢; tauto)
          · intro c hc
            refine (form c hc).imp_right ?_
            rintro ⟨w',hw,e⟩
            exact ⟨w',by simp only [List.mem_append, List.mem_cons] at hw ⊢; tauto,e⟩
        · rw [if_neg (by simpa using hs)] at h
          obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
          by_cases used : ∃ c ∈ C, c.2 = m ∧ c.1 ≤ w
          · obtain ⟨c,hc,rfl,hw⟩ := used
            have p := List.perm_cons_erase hc
            have pw' : (c :: C.erase c).Pairwise fun a b => a.2 &&& b.2 = 0 := p.pairwise pw (fun {a b} q => by rw [Nat.and_comm]; exact q)
            have q := List.pairwise_cons.mp pw'
            have pos := noW_pos h1
            have total : (C.map Prod.fst).sum = c.1 + ((C.erase c).map Prod.fst).sum := by
              rw [(p.map Prod.fst).sum_eq]; simp
            refine ih h1 (C := C.erase c) (by rw [List.length_erase_of_mem hc, len]; rfl) ?_ q.2 ?_ (by omega)
            · intro p hp
              have hp := (List.mem_filter.mp hp).1
              exact nz p (by simp only [List.mem_append, List.mem_cons] at hp ⊢; tauto)
            · intro d hd
              refine (form d (List.mem_of_mem_erase hd)).imp_right ?_
              rintro ⟨w',hw',e⟩
              have z : d.2 &&& c.2 = 0 := by rw [Nat.and_comm]; exact q.1 d hd
              refine ⟨w',List.mem_filter.mpr ⟨?_,beq_t.mpr z⟩,e⟩
              have ne : d.2 ≠ c.2 := by
                intro e
                rw [e, Nat.and_self] at z
                exact nz (w,c.2) (by simp) z
              simp only [List.mem_append, List.mem_cons, Prod.mk.injEq] at hw' ⊢
              tauto
          · refine iht _ h2 small ?_ ?_
            · intro p hp
              exact nz p (by simp only [List.mem_append, List.mem_cons] at hp ⊢; tauto)
            · intro c hc
              refine (form c hc).imp_right ?_
              rintro ⟨w',hw,e⟩
              refine ⟨w',?_,e⟩
              rcases List.mem_append.mp hw with q|q
              · exact List.mem_append_left _ q
              · rcases List.mem_cons.mp q with q|q
                · have q1 : w' = w := congrArg Prod.fst q
                  have q2 : c.2 = m := congrArg Prod.snd q
                  exact absurd ⟨c,hc,q2,q1 ▸ e⟩ used
                · exact List.mem_append_right _ q
    exact go L [] h (by simp) (by simpa using nz) (by simpa using form)

theorem onPath_bits {l : List Nat} {y : Nat} {s : List R} (lens : ∀ x ∈ s, 1 ≤ x.len ∧ x.len ≤ 6) (enc : Enc y l s) {j : Nat}
    (h : (onPath y l).testBit j = true) : ∃ a ∈ rowsEntries s, cl a = j := by
  induction l generalizing y s with
  | nil => simp [onPath] at h
  | cons i l ih =>
    cases s with
    | nil => exact enc.elim
    | cons x s =>
      obtain ⟨_,e1,e2,rest⟩ := enc
      have hx := lens x (by simp)
      have sc : scC trF y (i/6) = ix x.entry := by rw [scC_eq]; exact e1
      have hi : i%6 = x.len-1 := by omega
      unfold onPath at h
      simp only [sc, hi, mkC_eq, blC_eq, lsC_eq] at h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h|h
      · obtain ⟨a,ha,e⟩ := (row_bit (d := fwd) hx.1 hx.2 j).mp h
        exact ⟨a,by simp [rowsEntries]; exact Or.inl ha,e⟩
      · have ls : NF.ls (ix x.entry) (x.len-1) = ix x.lastEntry := fwd.ls_ok x hx.1 hx.2
        change (onPath (NF.ls (ix x.entry) (x.len-1)) l).testBit j = true at h
        rw [ls] at h
        obtain ⟨a,ha,e⟩ := ih (fun z hz => lens z (by simp [hz])) rest h
        exact ⟨a,by
          have : rowsEntries (x::s) = x.entries ++ rowsEntries s := by simp [rowsEntries]
          rw [this]; exact List.mem_append_right _ ha,e⟩

theorem image_bits {l : List Nat} {y : R} {s : List R} (ly : y.len = 6) (lens : ∀ x ∈ s, 1 ≤ x.len ∧ x.len ≤ 6)
    (enc : Enc (ix y.lastEntry) l s) {j : Nat} (h : (image (ix y.entry) l).testBit j = true) : ∃ a ∈ rowsEntries (y::s), cl a = j := by
  have e0 : rowsEntries (y::s) = y.entries ++ rowsEntries s := by simp [rowsEntries]
  unfold image at h
  simp only [mkC_eq, blC_eq, lsC_eq] at h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  rw [e0]
  rcases h with h|h
  · have rb := row_bit (d := fwd) (x := y) (by omega) (by omega) j
    rw [ly] at rb
    obtain ⟨a,ha,e⟩ := rb.mp h
    exact ⟨a,List.mem_append_left _ ha,e⟩
  · have ls : NF.ls (ix y.entry) 5 = ix y.lastEntry := by
      have := fwd.ls_ok y (by omega) (by omega)
      rw [ly] at this
      exact this
    change (onPath (NF.ls (ix y.entry) 5) l).testBit j = true at h
    rw [ls] at h
    obtain ⟨a,ha,e⟩ := onPath_bits lens enc h
    exact ⟨a,List.mem_append_right _ ha,e⟩
end Fast

theorem along_ok {b : Nat} {l : List Nat} {y : Nat} {s : List R} (lens : ∀ x ∈ s, 1 ≤ x.len ∧ x.len ≤ 6) (enc : Enc y l s) :
    total' (plain 50 b) s = Fast.along b l := by
  induction l generalizing y s with
  | nil => cases s with
    | nil => rfl
    | cons _ _ => exact enc.elim
  | cons i l ih =>
    cases s with
    | nil => exact enc.elim
    | cons x s =>
      obtain ⟨_,_,e2,rest⟩ := enc
      have := ih (fun z hz => lens z (by simp [hz])) rest
      have p := plain_step b x (lens x (by simp))
      have hi : x.len - 1 = i%6 := by omega
      rw [hi] at p
      simp only [total', Fast.along, List.map_cons, List.sum_cons] at this ⊢
      rw [this, p]

/-- the plain sums of all chains together -/
theorem plain_all {M b : Nat} (hb : 50 ≤ b) {K : List (List R)} (c : Counter M K reps) :
    720 * (b:Int) + (6*b-50) * (K.length - M) ≤ (K.map fun x => total' (plain 50 b) x).sum := by
  have fair : Fair Solo Pair (fun x : R => (x.entries.map (fun _ => (b:Int))).sum) (6*b-50) := by
    have e : ∀ x : R, (x.entries.map (fun _ => (b:Int))).sum = x.len * b := by
      intro x; simp [NRow.entries]
    refine ⟨by omega,?_,?_⟩
    · intro x hx
      dsimp only
      rw [e]
      have : (x.len:Int) ≤ 5 := by exact_mod_cast hx
      nlinarith
    · intro x y hx
      dsimp only
      rw [e, e]
      have : (x.len:Int) + y.len ≤ 5 := by exact_mod_cast hx.1
      nlinarith
  have s := counter_score c (fun _ => (b:Int)) (fun _ _ _ => rfl) _ fair
  have e1 : (reps.map fun _ => (b:Int)).sum = 720 * b := by
    rw [List.map_const', List.sum_replicate, reps_len, nsmul_eq_mul]; norm_cast
  have e2 : (fun y : R => -(6*(b:Int)-50) + (y.entries.map (fun _ => (b:Int))).sum) = plain 50 b := by
    funext y
    simp only [plain, NRow.entries, List.map_map, Function.comp_def, List.map_const', List.sum_replicate,
      List.length_range, nsmul_eq_mul]
    ring
  rw [e1, e2] at s
  exact s

theorem chains_apart {K : List (List R)} (h : (rowsEntries K.flatten).Pairwise apart) :
    K.Pairwise fun x y => ∀ a ∈ rowsEntries x, ∀ b ∈ rowsEntries y, apart a b := by
  induction K with
  | nil => exact List.Pairwise.nil
  | cons x K ih =>
    rw [List.flatten_cons, entries_cat, List.pairwise_append] at h
    refine List.pairwise_cons.mpr ⟨?_,ih h.2.1⟩
    intro y hy a ha b hb
    exact h.2.2 a ha b ((entries_sub (List.sublist_flatten_of_mem hy)).subset hb)

/-- There are no `n+1` chains when each of them has a sum below `T` or ends along a path of `S`, and `few` finds no such chains with the sum `s`. -/
theorem no_family {M b T n s : Nat} {S : List (List Nat)} (hb : 50 ≤ b)
    (total : (s:Int) ≤ 720 * (b:Int) + (6*b-50) * (((n+1:Nat):Int) - M))
    (few : Fast.few b T n s S = true) {K : List (List R)} (c : Counter M K reps) (len : K.length = n+1)
    (form : ∀ x ∈ K, (T:Int) ≤ total' (plain 50 b) x → ∃ pre y E, ∃ l ∈ S, x = pre ++ y::E ∧ y.len = 6 ∧ Enc (ix y.lastEntry) l E ∧
      total' (plain 50 b) x ≤ total' (plain 50 b) (y::E)) : False := by
  have lensK : ∀ x ∈ K, ∀ z ∈ x, 1 ≤ z.len ∧ z.len ≤ 6 := fun x hx z hz => c.lens z (List.mem_flatten.mpr ⟨x,hx,hz⟩)
  have form : ∀ x ∈ K, (T:Int) ≤ total' (plain 50 b) x → ∃ pre y E, ∃ l ∈ S, x = pre ++ y::E ∧ y.len = 6 ∧ Enc (ix y.lastEntry) l E ∧
      total' (plain 50 b) x ≤ (Fast.weight b l : Int) := by
    intro x hx big
    obtain ⟨pre,y,E,l,hl,e,ly,enc,le⟩ := form x hx big
    refine ⟨pre,y,E,l,hl,e,ly,enc,?_⟩
    have s := along_ok (b := b) (fun z hz => lensK x hx z (by rw [e]; simp [hz])) enc
    have p := plain_step b y (by omega)
    have q : total' (plain 50 b) (y::E) = plain 50 b y + total' (plain 50 b) E := by simp [total']
    rw [q, p, s, ly] at le
    norm_num at le
    have := Int.self_le_toNat (50 + Fast.along b l)
    unfold Fast.weight
    linarith
  have all := plain_all hb c
  rw [len] at all
  have all : (s:Int) ≤ (K.map fun x => total' (plain 50 b) x).sum := le_trans total all
  unfold Fast.few at few
  obtain ⟨few,few2⟩ := Bool.and_eq_true_iff.mp few
  obtain ⟨low,nz⟩ := Bool.and_eq_true_iff.mp few
  have low : (n+1)*(T-1) < s := by simpa using low
  -- one chain has at least the mean
  have one : ∃ x ∈ K, (s:Int) ≤ ((n+1:Nat):Int) * total' (plain 50 b) x := by
    by_contra! no
    refine Fast.sum_small (k := n+1) (s := s) (C := K.map fun x => (total' (plain 50 b) x, 0)) (by simpa using len) ?_ (by omega) ?_
    · intro d hd
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd
      exact no x hx
    · simpa [List.map_map, Function.comp_def] using all
  obtain ⟨c1,h1,mean⟩ := one
  have big1 : (T:Int) ≤ total' (plain 50 b) c1 := by
    by_contra! no
    have q1 : total' (plain 50 b) c1 ≤ ((T-1:Nat):Int) := by omega
    have q2 : (((n+1)*(T-1):Nat):Int) < s := by exact_mod_cast low
    push_cast at q2 mean
    nlinarith
  obtain ⟨pre1,y1,E1,l1,hl1,e1,ly1,enc1,le1⟩ := form c1 h1 big1
  obtain ⟨A,B,eK⟩ := List.append_of_mem h1
  have sub : ∀ x ∈ A ++ B, x ∈ K := by
    intro x hx
    rw [eK]
    rcases List.mem_append.mp hx with q|q <;> simp [q]
  have ap := chains_apart c.distinct
  have ap : (c1 :: (A ++ B)).Pairwise fun x y => ∀ a ∈ rowsEntries x, ∀ b ∈ rowsEntries y, apart a b := by
    rw [eK] at ap
    exact List.perm_middle.pairwise ap (fun {x y} h a ha d hd k => h d hd a ha k.symm)
  let f := normRelabelling y1.entry
  -- the image of a chain
  have im : ∀ x ∈ K, ∀ pre y E, ∀ l, x = pre ++ y::E → y.len = 6 → Enc (ix y.lastEntry) l E →
      ∀ j, (Fast.image (ix (relabelV f y.entry)) l).testBit j = true → ∃ a ∈ rowsEntries x, cl (relabelV f a) = j := by
    intro x hx pre y E l e ly enc j hj
    have enc' : Enc (ix (renameRow f y).lastEntry) l (E.map (renameRow f)) := by
      rw [last_move]; exact (enc_move f l).mpr enc
    obtain ⟨a,ha,r⟩ := Fast.image_bits (y := renameRow f y) ly (by
      intro z hz
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
      exact lensK x hx w (by rw [e]; simp [hw])) enc' hj
    rw [← List.map_cons (f := renameRow f), move_entries] at ha
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ha
    refine ⟨d,?_,r⟩
    rw [e, entries_cat]
    exact List.mem_append_right _ hd
  have disj : ∀ x y : List R, (∀ a ∈ rowsEntries x, ∀ b ∈ rowsEntries y, apart a b) → ∀ m m' : Nat,
      (∀ j, m.testBit j = true → ∃ a ∈ rowsEntries x, cl (relabelV f a) = j) →
      (∀ j, m'.testBit j = true → ∃ a ∈ rowsEntries y, cl (relabelV f a) = j) → m &&& m' = 0 := by
    intro x y h m m' hm hm'
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_contra no
    simp only [Bool.not_eq_false, Bool.and_eq_true] at no
    obtain ⟨a,ha,e⟩ := hm i no.1
    obtain ⟨d,hd,e'⟩ := hm' i no.2
    exact cl_ne (fun k => h a ha d hd ((relabelV_isRotated_iff f a d).mp k)) (e.trans e'.symm)
  have ex : ∀ x, ∃ m, x ∈ K → (total' (plain 50 b) x < T ∨ ∃ w : Nat, (w,m) ∈ Fast.images b S ∧ total' (plain 50 b) x ≤ w) ∧
      ∀ j, m.testBit j = true → ∃ a ∈ rowsEntries x, cl (relabelV f a) = j := by
    intro x
    by_cases hx : x ∈ K ∧ (T:Int) ≤ total' (plain 50 b) x
    · obtain ⟨pre,y,E,l,hl,e,ly,enc,le⟩ := form x hx.1 hx.2
      refine ⟨Fast.image (ix (relabelV f y.entry)) l, fun _ => ⟨Or.inr ⟨_,?_,le⟩, im x hx.1 pre y E l e ly enc⟩⟩
      exact List.mem_flatMap.mpr ⟨l,hl,List.mem_map.mpr ⟨_,List.mem_range.mpr (ix_lt _),rfl⟩⟩
    · refine ⟨0,fun h => ⟨Or.inl ?_, fun j hj => by simp at hj⟩⟩
      by_contra! big
      exact hx ⟨h,big⟩
  choose g hg using ex
  have first := im c1 h1 pre1 y1 E1 l1 e1 ly1 enc1
  have f0 : relabelV f y1.entry = idVtx 7 := relabelV_normRelabelling _
  rw [f0, ix0] at first
  have ap' := List.pairwise_cons.mp ap
  have h2 := List.all_eq_true.mp few2 l1 hl1
  have w1 : ¬ (n+1) * Fast.weight b l1 < s := by
    intro lt
    have lt : (((n+1) * Fast.weight b l1 : Nat):Int) < s := by exact_mod_cast lt
    push_cast at lt mean
    nlinarith
  have h2 := (Bool.or_eq_true_iff.mp h2).resolve_left (by simpa using w1)
  have pos := Fast.noW_pos h2
  refine Fast.noW_ok (C := (A++B).map fun x => (total' (plain 50 b) x, g x)) h2 ?_ ?_ ?_ ?_ ?_
  · have := len
    rw [eK] at this
    simp at this ⊢
    omega
  · intro p hp z
    have := List.all_eq_true.mp nz p (List.mem_filter.mp hp).1
    rw [z] at this
    exact absurd this (by decide)
  · refine List.pairwise_map.mpr ?_
    refine List.Pairwise.imp_of_mem ?_ ap'.2
    intro x y hx hy h
    exact disj x y h _ _ (hg x (sub x hx)).2 (hg y (sub y hy)).2
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd
    have q := hg x (sub x hx)
    refine q.1.imp_right ?_
    rintro ⟨w,hw,le⟩
    refine ⟨w,List.mem_filter.mpr ⟨hw,beq_t.mpr ?_⟩,le⟩
    rw [Nat.and_comm]
    exact disj c1 x (ap'.1 x hx) _ _ first q.2
  · rw [eK] at all
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, List.map_map, Function.comp_def] at all ⊢
    omega
end N7
