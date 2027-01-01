import Ends

/-! The faster search of `Fast` is right. -/
namespace N7.Fast
open SuperpermLowerBounds Hunter PreimageChain IntervalBound
set_option exponentiation.threshold 40000
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
attribute [local irreducible] tF tB sums mB

theorem wd_toNat (n i : Nat) : (wd n i).toNat = (n >>> (64*i)) % 2^64 := by
  unfold wd; exact UInt64.toNat_ofNat'
theorem wd_zero {U m : Nat} (h : U &&& m = 0) (i : Nat) : wd U i &&& wd m i = 0 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, wd_toNat, wd_toNat, ← Nat.and_mod_two_pow, ← Nat.shiftRight_and_distrib, h]
  simp
theorem wd_or (U m i : Nat) : wd U i ||| wd m i = wd (U ||| m) i := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_or, wd_toNat, wd_toNat, wd_toNat, ← Nat.or_mod_two_pow, ← Nat.shiftRight_or_distrib]
theorem dis_bits {U m : Nat} (h : U &&& m = 0) : dis (bits U) (bits m) = true := by
  unfold dis bits
  simp only [wd_zero h]
  decide
theorem join_bits {U m : Nat} (h : U &&& m = 0) : join (bits U) (bits m) = bits (U + m) := by
  unfold join bits
  simp only [wd_or, add_or _ _ h]

theorem ofFn_get {α : Type} {n : Nat} (f : Fin n → α) (d : α) {i : Nat} (hi : i < n) : (Array.ofFn f).getD i d = f ⟨i,hi⟩ := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dif_pos hi, Option.getD_some]
theorem mB_get {i : Nat} (h : i < 5040*6) : mB.getD i (bits 0) = bits (tF.ms.getD i 0) := by
  unfold mB; rw [ofFn_get _ _ h]

theorem sorted_get (V : Bits) (ps : Array Nat) {y : Nat} (hy : y < 5040) :
    (sorted V ps).getD y [] = ((rows ps y).filter fun c => dis V c.m).mergeSort fun a b => decide (b.g ≤ a.g) := by
  unfold sorted; rw [ofFn_get _ _ hy]
theorem sorted_pairwise (V : Bits) (ps : Array Nat) {y : Nat} (hy : y < 5040) :
    ((sorted V ps).getD y []).Pairwise fun a b => b.g ≤ a.g := by
  rw [sorted_get V ps hy]
  have := List.pairwise_mergeSort (le := fun a b : Nxt => decide (b.g ≤ a.g))
    (fun a b c h k => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) ((rows ps y).filter fun c => dis V c.m)
  exact this.imp fun h => of_decide_eq_true h
theorem sorted_mem (V : Bits) (ps : Array Nat) {y k e : Nat} (hy : y < 5040) (hk : k < 5) (he : e < 6)
    (free : dis V (row ps (tF.sc.getD (5*y+k) 0) e).m = true) :
    row ps (tF.sc.getD (5*y+k) 0) e ∈ (sorted V ps).getD y [] := by
  rw [sorted_get V ps hy, List.mem_mergeSort, List.mem_filter]
  refine ⟨List.mem_map.mpr ⟨6*k+e,List.mem_range.mpr (by omega),?_⟩,free⟩
  rw [show (6*k+e)/6 = k by omega, show (6*k+e)%6 = e by omega]
theorem top_le {l : List Nxt} (so : l.Pairwise fun a b => b.g ≤ a.g) : ∀ c ∈ l, c.g ≤ top l := by
  cases l with
  | nil => intro c hc; simp at hc
  | cons a t =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl|hc
    · exact Nat.le_refl _
    · exact (List.pairwise_cons.mp so).1 c hc

/-- what the search needs to know about one word: the rows that fit are in the list, and each is fine -/
theorem good_at {E : Env} {r : Rule} (et : E.t = tF) (ok : EnvOK E NF r) {V U u z y : Nat} (hy : y < 5040)
    (sub : ∀ m, U &&& m = 0 → V &&& m = 0) (first : u < E.T ∨ z ≤ E.G)
    (each : ∀ x < 5040, ∀ e < 6, row E.ps x e ∈ (sorted (bits V) E.ps).getD y [] → U &&& mk (NF.bl x) e = 0 → E.kap < z + (row E.ps x e).g →
      E.D.getD e 0 + E.s ≤ u + E.A.getD e 0 →
      Good NF r ⟨U + mk (NF.bl x) e, u + E.A.getD e 0 - E.D.getD e 0, z + (row E.ps x e).g - E.kap, NF.ls x e⟩) : Good NF r ⟨U,u,z,y⟩ := by
  refine Good.mk _ ?_ ?_
  · intro fl
    have := ok.T _ fl
    have g := ok.G
    change E.T ≤ u at this
    change z ≤ r.G
    omega
  · intro k hk e he al
    have tb := ok.t
    rw [et] at tb
    have sc := tb.sc y hy k hk
    have hx := ok.sc_lt y hy k hk
    obtain ⟨free,big,_,a⟩ := al
    have a := ok.al _ e he a
    change U &&& mk (NF.bl (NF.sc y k)) e = 0 at free
    change r.kap < z + N7.ps r.PR (NF.bl (NF.sc y k)) e at big
    change r.d e + E.s ≤ u + r.a e at a
    have m := sorted_mem (bits V) E.ps hy hk he
    rw [sc] at m
    have q := each _ hx e he (m (by
      unfold row; dsimp only
      rw [mB_get (by omega), tb.ms _ hx e he]
      exact dis_bits (sub _ free))) free
    unfold row at q
    dsimp only at q
    rw [ok.ps _ hx e he, ok.kap, ok.A e he, ok.D e he] at q
    exact q big a

theorem go_ok {E : Env} {r : Rule} (et : E.t = tF) (ok : EnvOK E NF r) {V : Nat} (n : Nat) :
    ∀ U u z l, l.Pairwise (fun a b => b.g ≤ a.g) → (∀ m, U &&& m = 0 → V &&& m = 0) → go E (sorted (bits V) E.ps) n (bits U) u z l = true →
      ∀ x < 5040, ∀ e < 6, row E.ps x e ∈ l → U &&& mk (NF.bl x) e = 0 → E.kap < z + (row E.ps x e).g →
      E.D.getD e 0 + E.s ≤ u + E.A.getD e 0 →
      Good NF r ⟨U + mk (NF.bl x) e, u + E.A.getD e 0 - E.D.getD e 0, z + (row E.ps x e).g - E.kap, NF.ls x e⟩ := by
  induction n with
  | zero => intro U u z l _ _ h; simp [go] at h
  | succ n ih =>
    intro U u z l so sub h x hx e he mem free big al
    cases l with
    | nil => simp at mem
    | cons c t =>
      obtain ⟨le,so'⟩ := List.pairwise_cons.mp so
      have tb := ok.t
      rw [et] at tb
      unfold go at h
      dsimp only at h
      split at h
      · rcases List.mem_cons.mp mem with rfl|hc
        · omega
        · have := le _ hc; omega
      have rest : go E (sorted (bits V) E.ps) n (bits U) u z t = true → row E.ps x e ∈ t →
          Good NF r ⟨U + mk (NF.bl x) e, u + E.A.getD e 0 - E.D.getD e 0, z + (row E.ps x e).g - E.kap, NF.ls x e⟩ :=
        fun h hc => ih U u z t so' sub h x hx e he hc free big al
      by_cases hc : row E.ps x e ∈ t
      · apply rest _ hc
        split at h
        · exact h
        · split at h
          · split at h
            · split at h
              · exact h
              · split at h
                · exact h
                · exact absurd h (by decide)
            · exact absurd h (by decide)
          · exact h
      · have ce : c = row E.ps x e := by
          rcases List.mem_cons.mp mem with q|q
          · exact q.symm
          · exact absurd q hc
        subst ce
        have em : (row E.ps x e).m = bits (mk (NF.bl x) e) := by
          unfold row; dsimp only; rw [mB_get (by omega), tb.ms _ hx e he]
        have en : (row E.ps x e).nx = NF.ls x e := by unfold row; dsimp only; rw [tb.ls _ hx e he]
        have ee : (row E.ps x e).e = e := rfl
        have hy := ok.ls_lt _ hx e he
        rw [em, en, ee] at h
        have step : ¬ u + E.A.getD e 0 < E.D.getD e 0 + E.s := by omega
        rw [if_neg step, dis_bits free, if_pos rfl] at h
        have sub' : ∀ m, (U + mk (NF.bl x) e) &&& m = 0 → V &&& m = 0 := by
          intro m hm
          rw [add_or _ _ free, Nat.and_or_distrib_right] at hm
          exact sub m (Nat.or_eq_zero_iff.mp hm).1
        split at h
        · rename_i first
          simp only [Bool.or_eq_true, decide_eq_true_eq] at first
          refine good_at et ok hy sub' first ?_
          split at h
          · rename_i small
            intro x' _ e' _ mem' _ big' _
            have := top_le (sorted_pairwise (bits V) E.ps hy) _ mem'
            omega
          · split at h
            · rename_i yes
              rw [join_bits free] at yes
              exact ih _ _ _ _ (sorted_pairwise _ _ hy) sub' yes
            · exact absurd h (by decide)
        · exact absurd h (by decide)

theorem srchB_ok {E : Env} {r : Rule} (et : E.t = tF) (ok : EnvOK E NF r) {V U u z y : Nat} (hy : y < 5040)
    (sub : ∀ m, U &&& m = 0 → V &&& m = 0) (h : srchB E (sorted (bits V) E.ps) (bits U) u z y = true) : Good NF r ⟨U,u,z,y⟩ := by
  unfold srchB at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  exact good_at et ok hy sub h.1 (go_ok et ok _ U u z _ (sorted_pairwise _ _ hy) sub h.2)

theorem gapB_ok {PR kap G U : Nat} (h : gapB (sorted (bits U) (sums tF PR)) (sums tF PR) PR kap G U = true) : ∀ r < 840, RingOK PR kap G U r := by
  intro r hr
  have h := allN_ok h r hr
  unfold ringB at h
  simp only [rPC_eq, rbC_eq, rmC_eq, prC_eq, rwC_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨a,g⟩ := h
  constructor
  · intro j hj
    exact of_decide_eq_true (allN_ok a j hj)
  · intro big dis j hj
    rcases g with g|g|g
    · omega
    · exact absurd dis g
    · refine srchB_ok (E := envN PR kap G) rfl (envN_ok PR kap G) (V := U) (rw_lt hr hj) ?_ (allN_ok g j hj)
      intro m hm
      rw [add_or _ _ dis, Nat.and_or_distrib_right] at hm
      exact (Nat.or_eq_zero_iff.mp hm).1

theorem goodB_okT {M b T q : Nat} {more : Bool} {c : Crt} (h0 : 0 < b) (hb : b ≤ 100) (h : goodB M b T q more c = true) (Q : Nat → Prop)
    (hQ : ∀ k, Q k → if more then q ≤ k else k = q) : DeadT M b T Q c.p := by
  by_cases k0 : c.kap = 0
  · refine good_okT (q := q) (more := more) h0 hb ?_ Q hQ
    unfold goodB at h; unfold good
    rw [if_pos k0] at h ⊢
    exact h
  · unfold goodB at h
    rw [if_neg k0] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨a,g,l,r⟩ := h
    have H := headF_ok a
    refine dead_ofT hb (closed_of H (gapB_ok g) (srch_ok (envL_ok b _ _ _) 1000 _ _ _ _ (by decide) l) ?_) Q hQ
    rcases or_t.mp r with r|r
    · exact Or.inl (beq_t.mp r)
    · exact Or.inr (srchB_ok (E := envR b T c.PR c.kap c.G) rfl (envR_ok b T _ _ _) (V := c.U) H.hy (fun _ h => h) r)

/-- a group of certificates -/
theorem groupB_ok {M b T q : Nat} {more : Bool} {C : List Pck} (h0 : 0 < b) (hb : b ≤ 100) (h : C.all (goodP M b T q more) = true) (Q : Nat → Prop)
    (hQ : ∀ k, Q k → if more then q ≤ k else k = q)
    (hT : ∀ k, Q k → ∀ t : Int, 720 * b + (6*b-50) * ((k:Int) - M) ≤ k * t → (T:Int) ≤ t) : ∀ l ∈ C.map Pck.p, Dead M b Q l := by
  intro l hl
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hl
  exact (goodB_okT h0 hb (List.all_eq_true.mp h c hc) Q hQ).dead hT
theorem groupB_okT {M b T q : Nat} {more : Bool} {C : List Pck} (h0 : 0 < b) (hb : b ≤ 100) (h : C.all (goodP M b T q more) = true) (Q : Nat → Prop)
    (hQ : ∀ k, Q k → if more then q ≤ k else k = q) : ∀ l ∈ C.map Pck.p, DeadT M b T Q l := by
  intro l hl
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hl
  exact goodB_okT h0 hb (List.all_eq_true.mp h c hc) Q hQ

/-- a group of certificates for ends -/
theorem groupEB_ok {M b q : Nat} {more : Bool} {C : List Pck} (hb : b ≤ 100) (h : C.all (goodEP M b q more) = true) (Q : Nat → Prop)
    (hQ : ∀ k, Q k → if more then q ≤ k else k = q) : ∀ l ∈ C.map Pck.p, DeadE M b Q l := by
  intro l hl
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hl
  have h := List.all_eq_true.mp h c hc
  unfold goodEP goodEB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨a,e,g,l⟩ := h
  have H := headF_ok a
  exact dead_end hb ⟨H.path,H.sum,H.hk,H.hG,H.hL,H.hU,H.q1,H.bal,H.cap,H.up,gapB_ok g,
    srch_ok (envL_ok b _ _ _) 1000 _ _ _ _ (by decide) l,ble_t.mp e⟩ Q hQ
end N7.Fast
