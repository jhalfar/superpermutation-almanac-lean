import LowerBounds.SCut
import LB11.Arith
import LB11.Table

/-!
# The engine finds nothing only if the search of `SSearch.lean` finds nothing

`goE_sound`: when `goE p fuel y P N f tab` returns a non-empty table, it returns `tab` itself, and the search of
`SSearch.lean` below the state `⟨y, T, P, N, f⟩` (with the leaf of the cut, `Sem`) finds nothing.  `walkE_root`
says the same for the states after the first piece.
-/

namespace SuperpermLowerBounds
namespace E11

open S

/-! ### Lists of states -/

theorem kid_app (A q2 C2 P N f d x : Nat) (T : Tr) (acc : List St) :
    kid A q2 C2 P N f d x T acc = kid A q2 C2 P N f d x T [] ++ acc := by
  rw [kid_eq, kid_eq]
  cases Nat.beq d 0 <;> cases Nat.beq f 1 <;> cases Nat.ble (N + q2 + C2) (P + A * d) <;>
    cases Nat.beq f 0 <;> cases Nat.ble N P <;> rfl

theorem walk_app (k A q2 C2 P N f : Nat) : ∀ (n D : Nat) (T : Tr) (acc : List St),
    walk k A q2 C2 P N f n D T acc = walk k A q2 C2 P N f n D T [] ++ acc := by
  intro n
  induction n with
  | zero => intro D T acc; rfl
  | succ n ih =>
    intro D T acc
    rw [walk_succ, walk_succ]
    cases Tr.mem T (canon k D)
    · show walk k A q2 C2 P N f n _ _ (kid A q2 C2 P N f n _ _ acc) =
        walk k A q2 C2 P N f n _ _ (kid A q2 C2 P N f n _ _ []) ++ acc
      rw [ih _ _ (kid A q2 C2 P N f n _ _ acc), kid_app, ih _ _ (kid A q2 C2 P N f n _ _ []),
        List.append_assoc]
    · rfl

theorem anyIdx_all {f : St → Nat → Bool} : ∀ (l : List St) (j : Nat),
    (∀ c ∈ l, ∀ i, f c i = false) → anyIdx f l j = false := by
  intro l
  induction l with
  | nil => intro j _; rfl
  | cons c t ih =>
    intro j h
    rw [anyIdx_cons, h c List.mem_cons_self, ih (j + 1) (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))]
    rfl

/-- With a leaf that does not look at the path, the recorded path does not matter. -/
theorem goK_keyfree (k A q2 C1 C2 bn : Nat) (leaf : St → List Nat → Bool)
    (hl : ∀ st key key', leaf st key = leaf st key') : ∀ (fuel : Nat) (st : St) (key key' : List Nat),
    goK k A q2 C1 C2 bn leaf fuel st key = goK k A q2 C1 C2 bn leaf fuel st key' := by
  intro fuel
  induction fuel with
  | zero => intro st key key'; exact hl st key key'
  | succ fuel ih =>
    intro st key key'
    rw [goK_succ, goK_succ]
    congr 1
    exact anyIdx_congr (fun c i => ih c _ _) _ _

/-- One step of the search finds nothing if the state is no violation and nothing is found below its children. -/
theorem goK_step_false (k A q2 C1 C2 bn : Nat) (leaf : St → List Nat → Bool)
    (hl : ∀ st key key', leaf st key = leaf st key') (fuel : Nat) (st : St) (key : List Nat)
    (hv : viol C1 bn st = false)
    (hc : ∀ c ∈ children k A q2 C2 st, goK k A q2 C1 C2 bn leaf fuel c [] = false) :
    goK k A q2 C1 C2 bn leaf (fuel + 1) st key = false := by
  rw [goK_succ, hv]
  show anyIdx _ _ 0 = false
  apply anyIdx_all
  intro c hc' i
  rw [goK_keyfree k A q2 C1 C2 bn leaf hl fuel c _ []]
  exact hc c hc'

/-! ### What the engine claims -/

/-- The leaf that is always `true` (the plain search). -/
def trueLeaf : St → List Nat → Bool := fun _ _ => true

/-- The leaf at the cut for part `p.j`: the states of the other parts are left to them. -/
noncomputable def leafJ (p : Par) : St → List Nat → Bool := fun st _ =>
  Nat.beq (shardOf st.y st.P % p.M) p.j && goK 11 p.A p.q2 p.C1 p.C2 p.bn trueLeaf p.cut st []

/-- What `goE p fuel` decides about a state: the plain search, or above the cut the search with the leaf of the
part. -/
noncomputable def Sem (p : Par) (fuel : Nat) (st : St) : Bool :=
  if p.cut ≤ fuel ∧ 0 < p.cut then goK 11 p.A p.q2 p.C1 p.C2 p.bn (leafJ p) (fuel - p.cut) st []
  else goK 11 p.A p.q2 p.C1 p.C2 p.bn trueLeaf fuel st []

/-- The engine is sound at one fuel. -/
def GoodE (p : Par) (fuel : Nat) : Prop :=
  ∀ (y : UInt64) (P N f : Nat) (T : Tr) (tab : Array Nat), Inv tab T → y.toNat < 17592186044416 →
    (goE p fuel y P N f tab).size ≠ 0 → goE p fuel y P N f tab = tab ∧ Sem p fuel ⟨y.toNat, T, P, N, f⟩ = false

theorem empty_size : (#[] : Array Nat).size = 0 := rfl

theorem kidE_sound {p : Par} {fuel : Nat} (hG : GoodE p fuel) (P N f d : Nat) (x : UInt64) (T : Tr)
    (tab : Array Nat) (hI : Inv tab T) (hx : x.toNat < 17592186044416)
    (hne : (kidE p fuel P N f d x tab).size ≠ 0) :
    kidE p fuel P N f d x tab = tab ∧ ∀ c ∈ kid p.A p.q2 p.C2 P N f d x.toNat T [], Sem p fuel c = false := by
  unfold kidE at hne ⊢
  rw [kid_eq]
  cases h1 : Nat.beq d 0 <;> cases h2 : Nat.beq f 1 <;> cases h3 : Nat.ble (N + p.q2 + p.C2) (P + p.A * d) <;>
    cases h4 : Nat.beq f 0 <;> cases h5 : Nat.ble N P <;>
    simp only [h1, h2, h3, h4, h5, cond_true, cond_false] at hne ⊢ <;>
    first
    | (simp; done)
    | (obtain ⟨e, hs⟩ := hG _ _ _ _ T tab hI hx hne
       exact ⟨e, by simpa using hs⟩)

theorem walkE_sound {p : Par} {fuel : Nat} (hG : GoodE p fuel) : ∀ (n : Nat) (P N f : Nat) (D : UInt64) (T : Tr)
    (tab : Array Nat), Inv tab T → D.toNat < 17592186044416 → (walkE p fuel P N f n D tab).size ≠ 0 →
    walkE p fuel P N f n D tab = tab ∧
      ∀ c ∈ walk 11 p.A p.q2 p.C2 P N f n D.toNat T [], Sem p fuel c = false := by
  intro n
  induction n with
  | zero =>
    intro P N f D T tab _ _ _
    unfold walkE
    exact ⟨rfl, fun c hc => by simp [walk_zero] at hc⟩
  | succ n ih =>
    intro P N f D T tab hI hD hne
    obtain ⟨hc, _⟩ := canonE_toNat D hD
    obtain ⟨hx, hxb⟩ := excE_toNat D hD
    obtain ⟨hy, hyb⟩ := doorcE_toNat (excE D) hxb
    have hh : hidx (canonE D) = hN (canonE D).toNat := by
      unfold hN
      rw [UInt64.ofNat_toNat]
    unfold walkE at hne ⊢
    rw [walk_succ, ← hc]
    simp only [hh] at hne ⊢
    generalize (canonE D).toNat = c at hne ⊢
    cases h0 : Nat.beq c 0
    · have hc0 : c ≠ 0 := fun e => by rw [e] at h0; cases h0
      rw [h0, Bool.cond_false] at hne
      rw [Bool.cond_false]
      generalize hr : probe tab c SZ (hN c) = r at hne ⊢
      cases h1 : Nat.ble SZ r
      · have hrs : r < SZ := Nat.lt_of_not_le (fun h => by rw [Nat.ble_eq_true_of_le h] at h1; cases h1)
        rw [h1, Bool.cond_false] at hne
        rw [Bool.cond_false]
        have hrs' : probe tab c SZ (hN c) < SZ := by rw [hr]; exact hrs
        have hL := lookup hI hc0 hrs'
        rw [hr] at hL
        cases h2 : Nat.beq (tab.getD r 0) c
        · have hne2 : tab.getD r 0 ≠ c := fun e => by rw [e, Nat.beq_refl] at h2; cases h2
          have hm : Tr.mem T c = false := by
            cases hm : Tr.mem T c
            · rfl
            · exact absurd (hL.1.mpr hm) hne2
          have h00 := hL.2 hm
          have hI1 := inv_ins hI hc0 hrs' hm
          rw [hr] at hI1
          rw [h2, Bool.cond_false] at hne
          rw [Bool.cond_false, hm, Bool.cond_false]
          rw [← hx, walk_app, ← hy]
          generalize hk : kidE p fuel P N f n (excE D) (tab.setIfInBounds r c) = t2 at hne ⊢
          by_cases e2 : t2.size = 0
          · rw [if_pos (by rw [e2]; rfl)] at hne
            exact absurd e2 hne
          · have e2' : ¬ ((t2.size == 0) = true) := fun h => e2 (by simpa using h)
            have hK := kidE_sound hG P N f n (excE D) (Tr.ins T c) _ hI1 hxb (by rw [hk]; exact e2)
            rw [hk] at hK
            rw [if_neg e2'] at hne
            rw [if_neg e2']
            generalize hw : walkE p fuel P N f n (doorcE (excE D)) t2 = t3 at hne ⊢
            by_cases e3 : t3.size = 0
            · rw [if_pos (by rw [e3]; rfl)] at hne
              exact absurd e3 hne
            · have e3' : ¬ ((t3.size == 0) = true) := fun h => e3 (by simpa using h)
              rw [hK.1] at hw
              have hW := ih P N f (doorcE (excE D)) (Tr.ins T c) _ hI1 hyb (by rw [hw]; exact e3)
              rw [hw] at hW
              rw [if_neg e3']
              refine ⟨?_, ?_⟩
              · rw [hW.1]
                exact set_restore tab r c (by rw [hI.size]; exact hrs) h00
              · intro st hst
                rcases List.mem_append.mp hst with h | h
                · exact hW.2 st h
                · exact hK.2 st h
        · have hm : Tr.mem T c = true := hL.1.mp (Nat.eq_of_beq_eq_true h2)
          rw [Bool.cond_true, hm, Bool.cond_true]
          exact ⟨rfl, fun c hc => absurd hc (by simp)⟩
      · rw [h1, Bool.cond_true] at hne
        exact absurd empty_size hne
    · rw [h0, Bool.cond_true] at hne
      exact absurd empty_size hne

/-! ### The six walks of a state -/

theorem mem_w {w : Nat → List St → List St} (hw : ∀ D acc, w D acc = w D [] ++ acc) {D : Nat} {acc : List St}
    {x : St} (h : x ∈ w D acc) : x ∈ w D [] ∨ x ∈ acc := by
  rw [hw] at h
  exact List.mem_append.mp h

theorem mem_six {w : Nat → List St → List St} (hw : ∀ D acc, w D acc = w D [] ++ acc) (base a b c : Nat)
    {x : St} (h : x ∈ six w base a b c) :
    x ∈ w (base + (a * 256 + b * 16 + c)) [] ∨ x ∈ w (base + (a * 256 + c * 16 + b)) [] ∨
    x ∈ w (base + (b * 256 + a * 16 + c)) [] ∨ x ∈ w (base + (b * 256 + c * 16 + a)) [] ∨
    x ∈ w (base + (c * 256 + a * 16 + b)) [] ∨ x ∈ w (base + (c * 256 + b * 16 + a)) [] := by
  unfold six at h
  rcases mem_w hw h with h | h
  · exact Or.inl h
  rcases mem_w hw h with h | h
  · exact Or.inr (Or.inl h)
  rcases mem_w hw h with h | h
  · exact Or.inr (Or.inr (Or.inl h))
  rcases mem_w hw h with h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  rcases mem_w hw h with h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  rcases mem_w hw h with h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · exact absurd h (by simp)

theorem leafJ_keyfree (p : Par) : ∀ st key key', leafJ p st key = leafJ p st key' := fun _ _ _ => rfl

theorem trueLeaf_keyfree : ∀ st key key', trueLeaf st key = trueLeaf st key' := fun _ _ _ => rfl

/-- One step of `Sem`. -/
theorem sem_succ_false (p : Par) (fuel : Nat) (st : St) (hv : viol p.C1 p.bn st = false)
    (hshard : fuel + 1 = p.cut → Nat.beq (shardOf st.y st.P % p.M) p.j = true)
    (hch : ∀ c ∈ children 11 p.A p.q2 p.C2 st, Sem p fuel c = false) : Sem p (fuel + 1) st = false := by
  unfold Sem
  by_cases hc1 : p.cut ≤ fuel + 1 ∧ 0 < p.cut
  · rw [if_pos hc1]
    by_cases hc2 : p.cut = fuel + 1
    · rw [hc2, Nat.sub_self, goK_zero]
      show (Nat.beq (shardOf st.y st.P % p.M) p.j && goK 11 p.A p.q2 p.C1 p.C2 p.bn trueLeaf p.cut st []) = false
      rw [hshard hc2.symm, Bool.true_and, hc2]
      apply goK_step_false _ _ _ _ _ _ _ trueLeaf_keyfree fuel st [] hv
      intro c hc
      have := hch c hc
      unfold Sem at this
      rw [if_neg (by omega)] at this
      exact this
    · rw [show fuel + 1 - p.cut = (fuel - p.cut) + 1 by omega]
      apply goK_step_false _ _ _ _ _ _ _ (leafJ_keyfree p) (fuel - p.cut) st [] hv
      intro c hc
      have := hch c hc
      unfold Sem at this
      rw [if_pos (by omega)] at this
      exact this
  · rw [if_neg hc1]
    apply goK_step_false _ _ _ _ _ _ _ trueLeaf_keyfree fuel st [] hv
    intro c hc
    have := hch c hc
    unfold Sem at this
    rw [if_neg (by omega)] at this
    exact this

/-! ### The engine is sound -/

theorem goE_sound (p : Par) : ∀ fuel, GoodE p fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro y P N f T tab _ _ hne
    unfold goE at hne
    exact absurd empty_size hne
  | succ fuel ih =>
    intro y P N f T tab hI hy hne
    obtain ⟨eB, hB, eA, hA, eb, hb, ec, hc⟩ := seamParts y hy
    unfold goE at hne ⊢
    cases hcut : cutOut p (fuel + 1) y P
    · rw [hcut, Bool.cond_false] at hne
      rw [Bool.cond_false]
      cases hv : (Nat.beq f 2 && !Nat.ble (N + p.C1) (P + p.bn))
      · rw [hv, Bool.cond_false] at hne
        rw [Bool.cond_false]
        -- the six walks, one after the other
        have walkStep : ∀ (D : UInt64) (t : Array Nat), D.toNat < 17592186044416 → t = tab →
            (walkE p fuel P N f 10 D t).size ≠ 0 →
            walkE p fuel P N f 10 D t = tab ∧
              ∀ c ∈ walk 11 p.A p.q2 p.C2 P N f 10 D.toNat T [], Sem p fuel c = false := by
          intro D t hD ht hne'
          rw [ht] at hne' ⊢
          exact walkE_sound ih 10 P N f D T tab hI hD hne'
        dsimp only at hne ⊢
        generalize y % 4294967296 * 4096 = B at hne ⊢ eB hB
        generalize y / 1099511627776 = a at hne ⊢ eA hA
        generalize y / 68719476736 % 16 = b at hne ⊢ eb hb
        generalize y / 4294967296 % 16 = c at hne ⊢ ec hc
        have hD1 := seam_toNat B a b c hB hA hb hc
        have hD2 := seam_toNat B a c b hB hA hc hb
        have hD3 := seam_toNat B b a c hB hb hA hc
        have hD4 := seam_toNat B b c a hB hb hc hA
        have hD5 := seam_toNat B c a b hB hc hA hb
        have hD6 := seam_toNat B c b a hB hc hb hA
        generalize h1 : walkE p fuel P N f 10 (B + (a * 256 + b * 16 + c)) tab = t1 at hne ⊢
        by_cases e1 : t1.size = 0
        · rw [if_pos (by rw [e1]; rfl)] at hne
          exact absurd e1 hne
        have W1 := walkStep _ tab hD1.2 rfl (by rw [h1]; exact e1)
        rw [h1] at W1
        rw [if_neg (fun h => e1 (by simpa using h))] at hne ⊢
        rw [W1.1] at hne ⊢
        generalize h2 : walkE p fuel P N f 10 (B + (a * 256 + c * 16 + b)) tab = t2 at hne ⊢
        by_cases e2 : t2.size = 0
        · rw [if_pos (by rw [e2]; rfl)] at hne
          exact absurd e2 hne
        have W2 := walkStep _ tab hD2.2 rfl (by rw [h2]; exact e2)
        rw [h2] at W2
        rw [if_neg (fun h => e2 (by simpa using h))] at hne ⊢
        rw [W2.1] at hne ⊢
        generalize h3 : walkE p fuel P N f 10 (B + (b * 256 + a * 16 + c)) tab = t3 at hne ⊢
        by_cases e3 : t3.size = 0
        · rw [if_pos (by rw [e3]; rfl)] at hne
          exact absurd e3 hne
        have W3 := walkStep _ tab hD3.2 rfl (by rw [h3]; exact e3)
        rw [h3] at W3
        rw [if_neg (fun h => e3 (by simpa using h))] at hne ⊢
        rw [W3.1] at hne ⊢
        generalize h4 : walkE p fuel P N f 10 (B + (b * 256 + c * 16 + a)) tab = t4 at hne ⊢
        by_cases e4 : t4.size = 0
        · rw [if_pos (by rw [e4]; rfl)] at hne
          exact absurd e4 hne
        have W4 := walkStep _ tab hD4.2 rfl (by rw [h4]; exact e4)
        rw [h4] at W4
        rw [if_neg (fun h => e4 (by simpa using h))] at hne ⊢
        rw [W4.1] at hne ⊢
        generalize h5 : walkE p fuel P N f 10 (B + (c * 256 + a * 16 + b)) tab = t5 at hne ⊢
        by_cases e5 : t5.size = 0
        · rw [if_pos (by rw [e5]; rfl)] at hne
          exact absurd e5 hne
        have W5 := walkStep _ tab hD5.2 rfl (by rw [h5]; exact e5)
        rw [h5] at W5
        rw [if_neg (fun h => e5 (by simpa using h))] at hne ⊢
        rw [W5.1] at hne ⊢
        have W6 := walkStep _ tab hD6.2 rfl hne
        refine ⟨W6.1, ?_⟩
        apply sem_succ_false
        · rw [viol_eq]
          exact hv
        · intro hf
          unfold cutOut at hcut
          rw [show Nat.beq (fuel + 1) p.cut = true from Nat.beq_eq_true_eq _ _ ▸ hf, Bool.true_and] at hcut
          cases h : Nat.beq (shardOf y.toNat P % p.M) p.j
          · rw [h] at hcut; cases hcut
          · rfl
        · intro x hx
          unfold children at hx
          rcases mem_six (fun D acc => walk_app 11 p.A p.q2 p.C2 P N f (Nat.sub 11 1) D T acc) _ _ _ _ hx with hx | hx | hx | hx | hx | hx
          · apply W1.2 x; rw [hD1.1, eB, eA, eb, ec]; exact hx
          · apply W2.2 x; rw [hD2.1, eB, eA, eb, ec]; exact hx
          · apply W3.2 x; rw [hD3.1, eB, eA, eb, ec]; exact hx
          · apply W4.2 x; rw [hD4.1, eB, eA, eb, ec]; exact hx
          · apply W5.2 x; rw [hD5.1, eB, eA, eb, ec]; exact hx
          · apply W6.2 x; rw [hD6.1, eB, eA, eb, ec]; exact hx
      · rw [hv, Bool.cond_true] at hne
        exact absurd empty_size hne
    · rw [Bool.cond_true]
      refine ⟨rfl, ?_⟩
      unfold cutOut at hcut
      rw [Bool.and_eq_true] at hcut
      have h1 : fuel + 1 = p.cut := Nat.eq_of_beq_eq_true hcut.1
      have h2 : Nat.beq (shardOf y.toNat P % p.M) p.j = false := by
        have := hcut.2
        cases h : Nat.beq (shardOf y.toNat P % p.M) p.j
        · rfl
        · rw [h] at this; cases this
      unfold Sem
      rw [if_pos ⟨by omega, by omega⟩, ← h1, Nat.sub_self, goK_zero]
      show (Nat.beq (shardOf y.toNat P % p.M) p.j && _) = false
      rw [h2, Bool.false_and]

end E11
end SuperpermLowerBounds
