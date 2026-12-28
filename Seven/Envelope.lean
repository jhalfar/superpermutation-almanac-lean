import Seven.Curve

/-! The search accepts any certified lower bounds on the scores of opposite
cuts already exposed or still possible. The bounds only involve arithmetic. -/

namespace SuperpermLowerBounds.Seven

open PS (TRow IsSeq holesT linksT)
open KS (phiAt hdK revA potN potS fK cutF codeF RuleK)

variable {k : ℕ}

variable (C : Scale) (J : Task) (D : Bounds)

/-- All obligations are local. At a later cut the intervening segment has
u internal heavy links. It can start behind one more heavy link. -/
structure Sound : Prop where
  initial : ∀ x, J.lo ≤ x → x ≤ J.hi → 0 ≤ projected C J 0 0 0 x
  prev : ∀ e t d x, e ≤ 1 → t+e ≤ J.s → d ≤ x → J.lo ≤ x → x ≤ J.hi →
    D.prev e t d ≤ projected C J e t d x
  next : ∀ t r d v y u, t+u ≤ v → v ≤ t+u+1 → v ≤ J.s → d ≤ y → y ≤ J.hi →
    D.next t r d ≤ D.prev 0 v y - (C.a:ℤ)*min (J.P v y) (r+J.P u (y-d))

theorem pick_eq : pick = fK := rfl

theorem own_eq {A : List TRow} (ha : A ≠ []) (z : TRow) (B : List TRow) (hz : z.1 ≤ 1) :
    score C k A (z::B) = own C z.1 (linksT A) A.length (holesT k A) := by
  unfold score own core wtNeg
  rw [pick_eq]
  rw [KS.phiAt_cons _ _ _ ha,KS.phiAt_cons _ _ _ ha]
  simp only [KS.fK_eq _ _ _ _ _ _ _ hz, Nat.cast_zero, zero_mul]

theorem linear (e t r d : ℕ) (h : e ≤ 1) :
    core C e t r d = core C e t 0 d + (C.a:ℤ)*r := by
  unfold core
  rw [pick_eq]
  rw [KS.fK_eq _ _ _ _ _ _ _ h,KS.fK_eq _ _ _ _ _ _ _ h]
  push_cast
  ring

theorem monotone_projection (e t d x : ℕ) : projected C J 0 t d x ≤ projected C J e t d x := by
  apply rank_mono
  · exact sub_le_sub_left (KS.fK_le _ _ _ _ _ _ _) _
  · exact sub_le_sub_left (KS.fK_le _ _ _ _ _ _ _) _

theorem projection_le {L A : List TRow} (n : L ≠ []) (hs : linksT L = J.s)
    (hb : J.P J.s (holesT k L) < L.length) (ha : A ≠ []) (z : TRow) (B : List TRow)
    (hz : z.1 ≤ 1) :
    projected C J z.1 (linksT A) (holesT k A) (holesT k L) - (C.a:ℤ)*A.length ≤
      opposite C k L A (z::B) := by
  unfold projected opposite
  rw [KS.phiAt_end _ _ _ n,KS.phiAt_end _ _ _ n,hs,KS.phiAt_cons _ _ _ ha,KS.phiAt_cons _ _ _ ha]
  have hw : potN 0 1 3 J.s L.length (holesT k L) = potN 0 1 3 J.s 0 (holesT k L) := by
    simp [KS.potN_eq]
  have hv : fK (potN 0 1 3) (potS 0 1 3) z.1 (linksT A) A.length (holesT k A) =
      wtNeg z.1 (linksT A) (holesT k A) := by
    simp [wtNeg,pick_eq,KS.fK_eq _ _ _ _ _ _ _ hz]
  rw [hw,hv]
  have h := linear C z.1 (linksT A) A.length (holesT k A) hz
  unfold core at *
  rw [pick_eq] at h ⊢
  rw [h]
  have hbound := KS.potN_mono C.a C.b C.h J.s (holesT k L) hb
  unfold rank
  rw [Nat.succ_eq_add_one] at hbound
  omega

structure Gap (k : ℕ) (L : List TRow) : Prop where
  ne : L ≠ []
  tags : ∀ x ∈ L, x.1 ≤ 1
  links : linksT L = J.s
  low : J.lo ≤ holesT k L
  high : holesT k L ≤ J.hi
  big : J.P J.s (holesT k L) < L.length
  proper : ∀ U X W, L = U ++ X ++ W → X ≠ [] → X.length < L.length →
    X.length ≤ J.P (linksT X) (holesT k X)

variable {C J D} {L A B : List TRow} {y : TRow}

theorem Gap.info (g : Gap J k L) (a : A ≠ []) (eqn : L = A ++ y::B) :
    y.1 ≤ 1 ∧ linksT A + y.1 ≤ J.s ∧ holesT k A ≤ holesT k L := by
  have t := g.tags y (by rw [eqn]; simp)
  have h := PS.linksT_append A y B a
  rw [←eqn,g.links] at h
  refine ⟨t,?_,?_⟩
  · split at h <;> omega
  rw [eqn,PS.holesT_append]
  omega

theorem Sound.before (s : Sound C J D) (g : Gap J k L)
    (a : A ≠ []) (eqn : L = A ++ y::B) :
    D.prev y.1 (linksT A) (holesT k A) - (C.a:ℤ)*A.length ≤ opposite C k L A (y::B) := by
  obtain ⟨tag,h1,h2⟩ := g.info a eqn
  exact (sub_le_sub_right (s.prev _ _ _ _ tag h1 h2 g.low g.high) _).trans
    (projection_le C J g.ne g.links g.big a y B tag)

theorem Sound.initial_nonneg (s : Sound C J D) (g : Gap J k L) :
    0 ≤ opposite C k L [] L := by
  have init := s.initial _ g.low g.high
  have p := KS.potN_mono C.a C.b C.h J.s (holesT k L) g.big
  rw [Nat.succ_eq_add_one] at p
  have hw : potN 0 1 3 J.s L.length (holesT k L) = potN 0 1 3 J.s 0 (holesT k L) := by
    simp [KS.potN_eq]
  have base : core C 0 0 0 0 = 0 := by
    simp [core,pick_eq,KS.fK_eq _ _ _ 0 _ _ _ (by decide)]
  have w : wtNeg 0 0 0 = 0 := by
    simp [wtNeg,pick_eq,KS.fK_eq _ _ _ 0 _ _ _ (by decide)]
  unfold projected at init
  rw [base,w,sub_zero,sub_zero] at init
  unfold opposite
  rw [KS.phiAt_nil,KS.phiAt_nil,KS.phiAt_end _ _ _ g.ne,KS.phiAt_end _ _ _ g.ne,
    g.links,sub_zero,sub_zero,hw]
  exact init.trans (rank_mono C p le_rfl)

theorem Sound.after (s : Sound C J D) (g : Gap J k L)
    {E : List TRow} (a : A ≠ []) (e : E ≠ []) (eqn : L = (A ++ E) ++ y::B) :
    D.next (linksT A) A.length (holesT k A) ≤ opposite C k L (A ++ E) (y::B) := by
  have nz : A ++ E ≠ [] := by simp [a]
  obtain ⟨tag,h1,h2⟩ := g.info nz eqn
  have ee : linksT A + linksT E ≤ linksT (A ++ E) ∧
      linksT (A ++ E) ≤ linksT A + linksT E + 1 := by
    obtain ⟨z,V,rfl⟩ := List.exists_cons_of_ne_nil e
    rw [PS.linksT_append A z V a]
    split <;> omega
  have w : holesT k (A ++ E) = holesT k A + holesT k E := PS.holesT_append _ _
  have p := g.proper A E (y::B) eqn e (by simp [eqn]; omega)
  have q := g.proper [] (A ++ E) (y::B) (by simp [eqn]) nz (by simp [eqn])
  have c : (A ++ E).length ≤ min (J.P (linksT (A ++ E)) (holesT k (A ++ E)))
      (A.length+J.P (linksT E) (holesT k (A ++ E)-holesT k A)) := by
    apply le_min q
    rw [w,Nat.add_sub_cancel_left,List.length_append]
    omega
  have b := s.next _ A.length (holesT k A) _ (holesT k (A ++ E)) _ ee.1 ee.2
    (by omega) (by omega) (h2.trans g.high)
  have l := s.prev 0 (linksT (A ++ E)) (holesT k (A ++ E)) _ (by decide)
    (by omega) h2 g.low g.high
  refine b.trans (le_trans ?_ (projection_le C J g.ne g.links g.big nz y B tag))
  exact sub_le_sub (l.trans (monotone_projection C J _ _ _ _))
    (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr c) (by positivity))

def Ready (C : Scale) (k : ℕ) (L A B : List TRow) (z M : ℤ) : Prop :=
  -z ≤ M ∨ ∃ E y V, B = E ++ y::V ∧ opposite C k L (A ++ E) (y::V) ≤ z

theorem Sound.ready (s : Sound C J D) {x : TRow} (g : Gap J k (x::B))
    (good : Good C k (x::B)) :
    ∃ z, z ≤ 0 ∧ (∀ U V, x::B = U ++ V → z ≤ score C k U V) ∧
      Ready C k (x::B) [x] B z 0 := by
  obtain ⟨z,neg,lb,U,V,eqn,h⟩ := witness C good
  refine ⟨z,neg,lb,?_⟩
  by_cases u : U = []
  · subst U
    rw [List.nil_append] at eqn
    rw [←eqn] at h
    exact Or.inl (by have := s.initial_nonneg g; omega)
  by_cases v : V = []
  · subst V
    rw [List.append_nil] at eqn
    rw [←eqn] at h
    simp [opposite,rank,C.zero] at h
    exact Or.inl (by omega)
  obtain ⟨w,E,rfl⟩ := List.exists_cons_of_ne_nil u
  obtain ⟨y,T,rfl⟩ := List.exists_cons_of_ne_nil v
  simp only [List.cons_append,List.cons.injEq] at eqn
  rw [←eqn.1] at h
  exact Or.inr ⟨E,y,T,eqn.2,h⟩

theorem Sound.step (s : Sound C J D) (g : Gap J k L) (a : A ≠ []) (eqn : L = A ++ y::B)
    {z m M : ℤ} (neg : z ≤ 0) (lb : z ≤ score C k A (y::B)) (m0 : z ≤ m)
    (ready : Ready C k L A (y::B) z M) :
    let w := fK (f C D 0) (f C D 1) y.1 (linksT A) A.length (holesT k A)
    z ≤ min m w ∧ allow D (linksT A) A.length (holesT k A) (min m w) (max M w) = true ∧
    Ready C k L (A ++ [y]) B z (max M w) := by
  intro w
  have tag := (g.info a eqn).1
  rw [own_eq C a _ _ tag] at lb
  have hw : w = f C D y.1 (linksT A) A.length (holesT k A) := by
    unfold w
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp tag with q|q <;> rw [q] <;> rfl
  have mw : z ≤ min m w := le_min m0 (hw.symm ▸ signed_ge neg lb)
  refine ⟨mw,?_⟩
  have accepted (h : -z ≤ max M w) :
      allow D (linksT A) A.length (holesT k A) (min m w) (max M w) = true ∧
      Ready C k L (A ++ [y]) B z (max M w) := by
    refine ⟨?_,Or.inl h⟩
    simp only [allow,cutF,Bool.or_eq_true,decide_eq_true_eq]
    exact Or.inl (Or.inr (by omega))
  rcases ready with prior|⟨E,v,U,b,peak⟩
  · exact accepted (prior.trans (le_max_left _ _))
  by_cases empty : E = []
  · subst E
    rw [List.nil_append] at b
    rw [List.append_nil,←b] at peak
    apply accepted
    apply le_trans _ (le_max_right _ _)
    rw [hw]
    exact signed_witness lb ((s.before g a eqn).trans peak)
  have whole : L = (A ++ E) ++ v::U := by rw [eqn,b,List.append_assoc]
  have cut := (s.after g a empty whole).trans (peak.trans mw)
  refine ⟨?_,Or.inr ?_⟩
  · simp only [allow,cutF,Bool.or_eq_true,decide_eq_true_eq]
    exact Or.inr cut
  obtain ⟨u,T,rfl⟩ := List.exists_cons_of_ne_nil empty
  simp only [List.cons_append,List.cons.injEq] at b
  refine ⟨T,v,U,b.2,?_⟩
  rw [List.append_assoc,List.singleton_append,b.1]
  exact peak

/- Plain-rule part adapted from Jakub Halfar's KS.ruleK_of_good
   in KPot.lean of L-0027 (Apache 2.0). The witness is now z. -/
open KS (kBad kLevN kLevS anyLe anyLe_true allowedF)
theorem Sound.along (s : Sound C J D) (gap : Gap J k L) {z : ℤ}
    (neg : z ≤ 0) (lb : ∀ X Y, L = X ++ Y → z ≤ score C k X Y) :
    ∀ (B A : List TRow) (m M : ℤ), L = A ++ B → A ≠ [] → z ≤ m → Ready C k L A B z M →
      RuleK k (codeF J.P J.s J.lo J.hi) (f C D 0) (f C D 1) (allow D)
        (linksT A) A.length (holesT k A) m M B := by
  intro B
  have hk1 := gap.tags
  have hs := gap.links
  have hlo := gap.low
  have hhi := gap.high
  have hbig := gap.big
  have hpart := gap.proper
  induction B with
  | nil =>
    intro A m M hL hA _ _
    have hLA : L = A := by simpa using hL
    subst hLA
    show codeF J.P J.s J.lo J.hi (linksT L) L.length (holesT k L) = 1
    have hb : kBad J.P J.s J.lo J.hi (linksT L) L.length (holesT k L) = true := by
      simp only [kBad, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨⟨⟨hs, hlo⟩, hhi⟩, hbig⟩
    simp only [codeF, hb, ite_true]
  | cons y B' ih =>
    intro A m M hL hA hm hM
    obtain ⟨kd, Q⟩ := y
    have hLne : L ≠ [] := by
      rw [hL]
      simp
    have hkd : kd ≤ 1 := hk1 (kd, Q) (by rw [hL]; simp)
    have hApos : 0 < A.length := List.length_pos_iff.mpr hA
    have hlenL : L.length = A.length + ((kd, Q) :: B').length := by
      rw [hL, List.length_append]
    have hholes : holesT k L = holesT k A + holesT k ((kd, Q) :: B') := by
      rw [hL, PS.holesT_append]
    have hlinks := PS.linksT_append A (kd, Q) B' hA
    rw [← hL, hs] at hlinks
    have hz : (if ((kd, Q) : TRow).1 = 0 then 0 else 1) = kd := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hkd with h0 | h0 <;> simp [h0]
    rw [hz] at hlinks
    -- the parts obey the caps
    have hBpart : ((kd, Q) :: B').length
        ≤ J.P (linksT ((kd, Q) :: B')) (holesT k ((kd, Q) :: B')) :=
      hpart A _ [] (by rw [hL]; simp) (by simp) (by omega)
    have hApart : A.length ≤ J.P (linksT A) (holesT k A) :=
      hpart [] A ((kd, Q) :: B') (by rw [hL]; simp) hA (by rw [hlenL]; simp)
    -- the plain rule
    have hnb : kBad J.P J.s J.lo J.hi (linksT A) A.length (holesT k A) = false := by
      rw [Bool.eq_false_iff]
      intro hb
      simp only [kBad, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
      obtain ⟨⟨⟨h1, _⟩, _⟩, h4⟩ := hb
      rw [h1] at hApart
      omega
    have hN : kd = 0 →
        kLevN J.P J.s J.lo (linksT A) A.length (holesT k A) (holesT k L) = true := by
      intro h0
      simp only [kLevN, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨by omega, hlo⟩, by omega⟩, ?_⟩
      have e1 : J.s - linksT A = linksT ((kd, Q) :: B') := by omega
      have e2 : holesT k L - holesT k A = holesT k ((kd, Q) :: B') := by omega
      rw [e1, e2]
      omega
    have hS : kd = 1 →
        kLevS J.P J.s J.lo (linksT A) A.length (holesT k A) (holesT k L) = true := by
      intro h0
      simp only [kLevS, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨by omega, hlo⟩, by omega⟩, ?_⟩
      have e1 : J.s - linksT A - 1 = linksT ((kd, Q) :: B') := by omega
      have e2 : holesT k L - holesT k A = holesT k ((kd, Q) :: B') := by omega
      rw [e1, e2]
      omega
    have hcode : codeF J.P J.s J.lo J.hi (linksT A) A.length (holesT k A) = 4 ∨
        codeF J.P J.s J.lo J.hi (linksT A) A.length (holesT k A) = 2 + kd := by
      unfold codeF
      rw [hnb]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hkd with h0 | h0
      · have hN' := anyLe_true hhi (hN h0)
        rw [hN', h0]
        by_cases hS' : anyLe (kLevS J.P J.s J.lo (linksT A) A.length (holesT k A)) J.hi = true
        · simp [hS']
        · simp [hS']
      · have hS' := anyLe_true hhi (hS h0)
        rw [hS', h0]
        by_cases hN' : anyLe (kLevN J.P J.s J.lo (linksT A) A.length (holesT k A)) J.hi = true
        · simp [hN']
        · simp [hN']
    obtain ⟨stepLow,stepCut,stepReady⟩ :=
      s.step gap hA hL neg (lb _ _ hL) hm hM
    -- the rule along the rest
    have e1 : linksT (A ++ [((kd, Q) : TRow)]) = linksT A + kd := by
      have h1 := PS.linksT_append A (kd, Q) [] hA
      have e0 : linksT [((kd, Q) : TRow)] = 0 := rfl
      rw [h1, e0, hz, Nat.add_zero]
    have e2 : (A ++ [((kd, Q) : TRow)]).length = A.length + 1 := by simp
    have e3 : holesT k (A ++ [((kd, Q) : TRow)]) = holesT k A + (k - 1 - Q.length) := by
      rw [PS.holesT_append]
      simp [holesT]
    have hrec := ih (A ++ [(kd,Q)]) _ _ (by rw [hL]; simp) (by simp) stepLow stepReady
    rw [e1,e2,e3] at hrec
    simp only [RuleK]
    exact ⟨hkd,hcode,stepCut,hrec⟩

end SuperpermLowerBounds.Seven
