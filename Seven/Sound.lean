import Seven.Labels

/-! Completeness of the geometric walk. The traversal lemmas of
Jakub Halfar's K16Sound are reused with a new checked arithmetic
transition. Parts of the proofs are adapted from K16Sound, Apache 2.0. -/

namespace SuperpermLowerBounds.Seven.Diagram

open PS (TRow Enc MInv LinkK PCont IsSeq relabSeq marks0)
open S (PermW WLink DoorEq Sub)
open KS (walkG fK RuleK KAlong)
open K16 (stepJ stepJ_sub stepJ_found jsM jsM_bit NoJS NoJSAlong)

section

variable (ci nxt : ℕ → ℕ) (s3 s4 : ℕ → List ℕ)
  (kb : ℕ) (code : Array Line) (js : Bool) (fg nt tp : ℕ)

def batch (fuel q : ℕ) (a : Action) (xs : List ℕ) (B : ByteArray) :=
  stepJ ci nxt (fun h e B' =>
      walk ci nxt s3 s4 kb code js fg nt tp fuel a.dest[h]! e B')
    kb a.mask js (ci (nxt q)) (a.mask != 0) xs B

theorem walk_succ (fuel i q : ℕ) (B : ByteArray) :
    walk ci nxt s3 s4 kb code js fg nt tp (fuel+1) i q B =
      if code[i]!.bad then ByteArray.empty
      else if fuel != fg || (q + 8192*code[i]!.d) % nt == tp then
        let B₁ := batch ci nxt s3 s4 kb code js fg nt tp fuel q code[i]!.left (s3 q) B
        if B₁.size = 0 then B₁
        else batch ci nxt s3 s4 kb code js fg nt tp fuel q code[i]!.right (s4 q) B₁
      else B := by
  rw [walk]
  simp only [batch,stepJ,beq_iff_eq]
  split_ifs <;> rfl

theorem walk_sub : ∀ (fuel i q : ℕ) (B : ByteArray),
    Sub (walk ci nxt s3 s4 kb code js fg nt tp fuel i q B) B := by
  intro fuel
  induction fuel
  · intro i q B
    rw [walk]
    exact S.sub_of_size_zero ByteArray.size_empty B
  · rename_i fuel ih
    intro i q B
    have sub : ∀ a xs X, Sub (batch ci nxt s3 s4 kb code js fg nt tp fuel q a xs X) X := by
      intro a xs X
      apply stepJ_sub
      exact fun _ _ _ => ih _ _ _
    rw [walk_succ]
    simp only
    split_ifs
    · exact S.sub_of_size_zero ByteArray.size_empty B
    · exact sub _ _ _
    · exact (sub _ _ _).trans (sub _ _ _)
    · exact Sub.refl B
end
variable {k : ℕ} {enc : List ℕ → ℕ} {ci nxt : ℕ → ℕ} {s3 s4 : ℕ → List ℕ} {jl : List ℕ}
  {st : ℕ} {U : Model} {G : Machine} {js : Bool} {fg nt tp : ℕ}

/-- Track a geometric witness with both its real signed extremes and a
diagram state dominating its compressed extreme. The ungated `RuleK`
witness is also carried to justify one-row lookahead at the fuel boundary. -/
theorem walk_complete (E : Enc k enc ci nxt s3 s4 jl st) (hk : 2 ≤ k)
    (hv : valid G U (k-1) = true) :
    ∀ (fuel : ℕ) (rest : List TRow) (t r d : ℕ) (m M : ℤ) (B : ByteArray) (last : List ℕ)
      (used : List (List ℕ)) (i : ℕ),
      PermW k last → (∀ u ∈ used, PermW k u) → MInv enc ci B used → PCont k last used rest →
      KAlong k enc U.raw U.light U.heavy U.cut fg nt tp fuel t r d m M last rest →
      RuleK k U.raw U.light U.heavy U.cut t r d m M rest →
      (js = true → NoJSAlong k last rest) →
      m ≤ 0 → 0 ≤ M → G.coversAt i (point t r d m M) = true →
      (walk ci nxt s3 s4 (k-1) G.code js fg nt tp fuel i (enc last) B).size = 0 := by
  intro fuel
  induction fuel
  · intros
    rw [walk]
    exact ByteArray.size_empty
  rename_i fuel ih
  intro rest t r d m M B last used i hlast hused hM hcont halong hrule hjs hm hp hcov
  rw [walk_succ]
  by_cases hb : G.code[i]!.bad = true
  · rw [ite_eq_left hb]
    exact ByteArray.size_empty
  rw [ite_eq_right hb]
  cases rest
  · simp only [RuleK] at hrule
    exact (hb (hit hv hcov hrule)).elim
  rename_i Q rest'
  obtain ⟨kd,Q⟩ := Q
  cases Q
  · exact hcont.elim
  rename_i v R
  obtain ⟨hR,hperm,hlink,hdoor,hnew,hpw,hcont'⟩ := hcont
  unfold KAlong at halong
  obtain ⟨hkd,hcode,hcut,hgate,_,halong'⟩ := halong
  have gate : (fuel != fg || (enc last + 8192*G.code[i]!.d) % nt == tp) = true := by
    rw [depth hv hcov]
    rcases hgate with h|h <;> simp [point,h]
  rw [ite_eq_left gate]
  have hjs1 : js = true → R ≠ [] → ¬ v ~r K16.tau2 k last := fun h => (hjs h).1
  have hjs2 : js = true → NoJSAlong k ((v::R).getLast (List.cons_ne_nil v R)) rest' :=
    fun h => (hjs h).2
  have hpv : PermW k v := hperm v List.mem_cons_self
  have hused' : ∀ u ∈ used ++ v::R, PermW k u := by
    intro u hu
    rcases List.mem_append.mp hu with h|h
    · exact hused u h
    · exact hperm u h
  have hc := can_of_cut (U:=U) hm hp hcode hcut
  simp only [RuleK] at hrule
  have hrule' := hrule.2.2.2
  rw [List.length_cons,show k-1-(R.length+1) = k-2-R.length by omega] at hrule'
  have hl := live_of_rule (by omega) (by omega) hrule'
  rw [← child_eq U hm hp] at hl
  have ha := advance hv hcov hb hkd (j:=R.length) (by omega) hc (by
    rw [show k-1-1-R.length = k-2-R.length by omega]
    exact hl)
  dsimp only at ha
  rw [show k-1-1-R.length = k-2-R.length by omega, child_eq U hm hp] at ha
  let a := G.code[i]!.act kd
  have hbit : (jsM js ci (ci (nxt (enc last))) (enc v) a.mask / 2^R.length) % 2 = 1 :=
    jsM_bit E hk hlast hpv ha.1 hjs1
  have hgo : (a.mask != 0) = true := by
    apply bne_iff_ne.mpr
    intro h
    have b : (a.mask / 2^R.length) % 2 = 1 := ha.1
    simp [h] at b
  have hsub : ∀ (a : Action) (n e : ℕ) (B' : ByteArray),
      Sub (walk ci nxt s3 s4 (k-1) G.code js fg nt tp fuel a.dest[n]! e B') B' :=
    fun a n e B' => walk_sub _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hwalk : ∀ B', MInv enc ci B' used →
      (walkG ci nxt (fun n e B'' =>
        walk ci nxt s3 s4 (k-1) G.code js fg nt tp fuel a.dest[n]! e B'')
        (k-1) (jsM js ci (ci (nxt (enc last))) (enc v) a.mask) (enc v) B').size = 0 := by
    intro B' hB'
    have h := KS.walkG_complete E
      (fun n e B'' => walk ci nxt s3 s4 (k-1) G.code js fg nt tp fuel a.dest[n]! e B'')
      (hsub a) R (k-2) (jsM js ci (ci (nxt (enc last))) (enc v) a.mask)
      v B' used hR hbit hperm hdoor hB' hused hnew hpw (by
        intro B'' hB''
        exact ih rest' _ _ _ _ _ B'' _ (used ++ v::R) _ (hperm _ (List.getLast_mem _))
          hused' hB'' hcont' halong' hrule' hjs2 (by omega) (by omega) ha.2)
    rw [show k-2+1 = k-1 by omega] at h
    exact h
  have hbatch : ∀ xs, enc v ∈ xs → ∀ X, MInv enc ci X used →
      (batch ci nxt s3 s4 (k-1) G.code js fg nt tp fuel (enc last) a xs X).size = 0 := by
    intro xs hx X hX
    exact stepJ_found ci nxt (fun n e B'' =>
      walk ci nxt s3 s4 (k-1) G.code js fg nt tp fuel a.dest[n]! e B'')
      (hsub a) (k-1) a.mask js (ci (nxt (enc last))) hgo
      (fun Y => MInv enc ci Y used) (fun _ _ h g => g.sub h) (enc v) hwalk hx hX
  have hfirst := stepJ_sub ci nxt (fun n e B'' =>
      walk ci nxt s3 s4 (k-1) G.code js fg nt tp fuel G.code[i]!.left.dest[n]! e B'')
    (hsub _) (k-1) G.code[i]!.left.mask js (ci (nxt (enc last)))
    (G.code[i]!.left.mask != 0) (s3 (enc last)) B
  simp only
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hkd with hk0|hk1
  · have hf := hbatch _ (E.s3_mem last v hlast hpv (hlink.1 hk0)) B hM
    simp only [a,hk0,Line.act,ite_true] at hf
    rw [ite_eq_left hf]
    exact hf
  · split_ifs with h
    · exact h
    · have hq := hbatch _ (E.s4_mem last v hlast hpv (hlink.2 hk1)) _ (hM.sub hfirst)
      simpa only [a,hk1,Line.act,one_ne_zero,ite_false,batch] using hq

/-- The arithmetic diagram can differ between shards. -/
theorem statement {sz fuel : ℕ}
    (E : Enc k enc ci nxt s3 s4 jl st) (hk : 3 ≤ k) (hnt : 0 < nt)
    (hs : ∀ tp, tp < nt → ∃ G : Machine, valid G U (k-1) = true ∧
      part ci nxt s3 s4 st (k-1) G.code js sz fuel fg nt tp = false) :
    K16.KStmt16 k js U.raw U.light U.heavy U.cut := by
  intro x0 rest0 hL hjs hrule
  obtain ⟨kd0,Q0⟩ := x0
  have hQ0 : Q0 ≠ [] := hL.pieces_ne (kd0,Q0) List.mem_cons_self
  obtain ⟨v0,R0,rfl⟩ := List.exists_cons_of_ne_nil hQ0
  have hv0 : PermW k v0 := hL.words _ List.mem_cons_self v0 List.mem_cons_self
  have hL' := hL.relabel hv0
  have hrule' := KS.ruleK_relab v0 rest0 _ _ _ _ _ hrule
  have hjsA : js = true → NoJSAlong k ((v0::R0).getLast (List.cons_ne_nil _ _)) rest0 :=
    fun h => K16.noJSAlong_of_noJS rest0 (kd0,v0::R0) (List.cons_ne_nil _ _)
      (fun y hy => hL.pieces_ne y (List.mem_cons_of_mem _ hy)) (hjs h)
  have hg : v0.map (S.relab v0) = List.range' 1 k := by
    rw [S.map_relab_self hv0.1,hv0.2.1]
  have hjsR : js = true → NoJSAlong k
      ((List.range' 1 k :: R0.map (List.map (S.relab v0))).getLast (List.cons_ne_nil _ _))
      (relabSeq v0 rest0) := by
    intro h
    rw [← hg,K16.getLast_map_cons]
    exact K16.noJSAlong_relab (by omega) hv0 rest0 _
      (hL.words _ List.mem_cons_self _ (List.getLast_mem _))
      (fun y hy => hL.words y (List.mem_cons_of_mem _ hy)) (hjsA h)
  have hshape : relabSeq v0 ((kd0,v0::R0)::rest0) =
      (kd0,List.range' 1 k :: R0.map (List.map (S.relab v0))) :: relabSeq v0 rest0 := by
    simp [relabSeq,S.map_relab_self hv0.1,hv0.2.1]
  rw [hshape] at hL'
  have elen : k-1-(kd0,v0::R0).2.length =
      k-2-(R0.map (List.map (S.relab v0))).length := by
    simp only [List.length_cons,List.length_map]
    omega
  rw [elen] at hrule'
  generalize R0.map (List.map (S.relab v0)) = R1 at hL' hrule' hjsR
  generalize relabSeq v0 rest0 = rest1 at hL' hrule' hjsR
  have hperm : ∀ w ∈ List.range' 1 k :: R1, PermW k w :=
    hL'.words (kd0,List.range' 1 k :: R1) List.mem_cons_self
  have hcl : List.Pairwise (fun a b => ¬ a ~r b)
      ((List.range' 1 k :: R1) ++ (rest1.map Prod.snd).flatten) := by
    have := hL'.classes
    simp only [List.map_cons,List.flatten_cons] at this
    exact this
  have hcl' := List.pairwise_append.mp hcl
  have hsz := hL'.size_le (kd0,List.range' 1 k :: R1) List.mem_cons_self
  have hR1 : R1.length ≤ k-2 := by
    simp only [List.length_cons] at hsz
    omega
  have hdoor := S.door_chain hk _ hperm
    (hL'.doors (kd0,List.range' 1 k :: R1) List.mem_cons_self) hcl'.1
  have hcont := PS.pcont_of_seq hk rest1 (kd0,List.range' 1 k :: R1) (List.range' 1 k :: R1)
    (List.cons_ne_nil _ _) hL' hcl'.2.2
  have hne1 : ∀ y ∈ rest1, y.2 ≠ [] :=
    fun y hy => hL'.pieces_ne y (List.mem_cons_of_mem _ hy)
  obtain ⟨tp,htp,hP⟩ := KS.kalong_gate (enc:=enc) (fg:=fg) hnt fuel rest1 _ _ _ _ _ _
    (KS.kalong_of_rule (enc:=enc) fg rest1 fuel _ _ _ _ _
      ((List.range' 1 k :: R1).getLast (List.cons_ne_nil _ _)) hne1 hrule')
  obtain ⟨D,hv,hno⟩ := hs tp htp
  have hin := start hv (h:=k-2-R1.length) (by omega)
  have h := PS.walk_complete E
    (fun n e B => walk ci nxt s3 s4 (k-1) D.code js fg nt tp fuel n e B)
    (fun n e B => walk_sub _ _ _ _ _ _ _ _ _ _ _ _ _ _) R1 (k-2)
    (List.range' 1 k) (marks0 sz) [] hR1 hperm hdoor (PS.minv_marks0 enc ci sz) (by simp)
    (by simp) hcl'.1 (by
      intro B' hB'
      exact walk_complete E (by omega) hv fuel rest1 0 1 (k-2-R1.length) 0 0 B' _
        (List.range' 1 k :: R1) _ (hperm _ (List.getLast_mem _)) hperm (by simpa using hB')
        hcont hP hrule' hjsR (by decide) (by decide) hin)
  rw [show k-2+1 = k-1 by omega,← E.st_eq] at h
  unfold part at hno
  simp [h] at hno

def spec (C : Scale) (caps : List (List ℕ)) (s lo hi : ℕ) : Model :=
  let P := PS.capF caps
  let D := tables C ⟨P,s,lo,hi⟩
  ⟨KS.codeF P s lo hi, f C D 0, f C D 1, D.next⟩

theorem plan_eq (C : Scale) (caps : List (List ℕ)) (s lo hi : ℕ) :
    plan (book C k caps s lo hi) = spec C caps s lo hi := by
  have code := KS.codeT_eq (lo:=lo) (KS.rowsR_spec caps s hi)
  unfold KS.rowsR at code
  simp only [plan,book,spec,KS.look2_tab2,lookup_eq,code,cached_eq]

theorem cap (C : Scale) (caps : List (List ℕ)) (s lo hi : ℕ) (js : Bool)
    (fuel ds nt : ℕ) (hk : 5 ≤ k) (hm : k ≤ 15) (hn : 0 < nt)
    (init : 0 ≤ previous C ⟨PS.capF caps,s,lo,hi⟩ 0 0 0)
    (hs : ∀ tp, tp < nt → ∃ q limit pa pb, pa ≤ tp ∧ tp < pb ∧
        execute C k caps s lo hi js q limit fuel ds nt pa pb = false)
    (hlow : ∀ j, j < s → PS.SeqCapLt k j (PS.capF caps j) (hi+1))
    (hprev : PS.SeqCapLt k s (PS.capF caps s) lo) :
    PS.SeqCapLt k s (PS.capF caps s) (hi+1) := by
  apply checked_levels (js:=js) hk hlow hprev (tables_sound C _ init)
  refine statement (U:=spec C caps s lo hi) (PS.encB_enc k (by omega) hm)
    (by omega) hn (sz:=(PS.permCodes k k).length) (fuel:=fuel) (fg:=fuel-ds) ?_
  intro tp lt
  obtain ⟨q,limit,pa,pb,l,r,v⟩ := hs tp lt
  simp only [execute,plan_eq] at v
  split at v
  · rename_i h
    refine ⟨_,h,?_⟩
    unfold run at v
    exact KS.par_false v tp l r
  · contradiction

end SuperpermLowerBounds.Seven.Diagram
