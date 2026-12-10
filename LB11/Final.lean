import LB11.Sound

/-!
# The search of `SSearch.lean` for 11 symbols from runs of the engine

`search_false_of_parts`: if the engine, cut at fuel `b` into `M` parts, returns a non-empty table for every part,
then `S.search 11 A q2 C1 C2 bn F = false`.
-/

namespace SuperpermLowerBounds
namespace E11

open S

theorem idc11 : idc 11 = 0x123456789AB := rfl

theorem walkE_root (p : Par) (F : Nat)
    (h : (walkE p F 0 0 1 10 0x123456789AB (Array.replicate SZ 0)).size ≠ 0) :
    ∀ c ∈ rootChildren 11 p.A p.q2 p.C2, Sem p F c = false := by
  intro c hc
  have W := walkE_sound (goE_sound p F) 10 0 0 1 0x123456789AB Tr.leaf _ inv_empty (by decide) h
  apply W.2 c
  unfold rootChildren at hc
  rw [idc11] at hc
  exact hc

theorem anyIdx_or (f g : St → Nat → Bool) : ∀ (l : List St) (j : Nat),
    anyIdx (fun c i => f c i || g c i) l j = (anyIdx f l j || anyIdx g l j) := by
  intro l
  induction l with
  | nil => intro j; rfl
  | cons c t ih =>
    intro j
    rw [anyIdx_cons, anyIdx_cons, anyIdx_cons, ih]
    cases f c j <;> cases g c j <;> cases anyIdx f t (j + 1) <;> cases anyIdx g t (j + 1) <;> rfl

theorem goK_or (k A q2 C1 C2 bn : Nat) (l1 l2 : St → List Nat → Bool) : ∀ (a : Nat) (st : St) (key : List Nat),
    goK k A q2 C1 C2 bn (fun s q => l1 s q || l2 s q) a st key =
      (goK k A q2 C1 C2 bn l1 a st key || goK k A q2 C1 C2 bn l2 a st key) := by
  intro a
  induction a with
  | zero => intro st key; rfl
  | succ a ih =>
    intro st key
    rw [goK_succ, goK_succ, goK_succ]
    cases viol C1 bn st
    · show anyIdx _ _ 0 = (anyIdx _ _ 0 || anyIdx _ _ 0)
      rw [← anyIdx_or]
      exact anyIdx_congr (fun c i => ih c (i :: key)) _ _
    · rfl

/-- The leaf that accepts the parts `0 … m`. -/
noncomputable def leafUpTo (A q2 C1 C2 bn b M m : Nat) : St → List Nat → Bool := fun st _ =>
  decide (shardOf st.y st.P % M ≤ m) && goK 11 A q2 C1 C2 bn trueLeaf b st []

theorem search_false_of_parts (A q2 C1 C2 bn F b M : Nat) (hb : 0 < b) (hbF : b ≤ F) (hM : 0 < M)
    (h : ∀ j, j < M → partOk A q2 C1 C2 bn F b M j = true) : search 11 A q2 C1 C2 bn F = false := by
  -- every part: the search with the leaf of the part finds nothing below a state after the first piece
  have hpart : ∀ j, j < M → ∀ c ∈ rootChildren 11 A q2 C2,
      goK 11 A q2 C1 C2 bn (leafJ ⟨A, q2, C1, C2, bn, b, M, j⟩) (F - b) c [] = false := by
    intro j hj c hc
    have hj' := h j hj
    unfold partOk at hj'
    have := walkE_root ⟨A, q2, C1, C2, bn, b, M, j⟩ F (by simpa using hj') c hc
    unfold Sem at this
    rw [if_pos ⟨hbF, hb⟩] at this
    exact this
  -- the parts together
  have hup : ∀ m, m < M → ∀ c ∈ rootChildren 11 A q2 C2,
      goK 11 A q2 C1 C2 bn (leafUpTo A q2 C1 C2 bn b M m) (F - b) c [] = false := by
    intro m
    induction m with
    | zero =>
      intro hm c hc
      have e : leafUpTo A q2 C1 C2 bn b M 0 = leafJ ⟨A, q2, C1, C2, bn, b, M, 0⟩ := by
        funext st key
        unfold leafUpTo leafJ
        congr 1
        cases hs : shardOf st.y st.P % M with
        | zero => rfl
        | succ s => rfl
      rw [e]
      exact hpart 0 hm c hc
    | succ m ih =>
      intro hm c hc
      have e : leafUpTo A q2 C1 C2 bn b M (m + 1) = fun st key =>
          leafUpTo A q2 C1 C2 bn b M m st key || leafJ ⟨A, q2, C1, C2, bn, b, M, m + 1⟩ st key := by
        funext st key
        unfold leafUpTo leafJ
        show (decide (shardOf st.y st.P % M ≤ m + 1) && _) =
          ((decide (shardOf st.y st.P % M ≤ m) && _) || (Nat.beq (shardOf st.y st.P % M) (m + 1) && _))
        generalize shardOf st.y st.P % M = s
        cases goK 11 A q2 C1 C2 bn trueLeaf b st []
        · simp
        · simp only [Bool.and_true]
          rw [beq_dec]
          by_cases h1 : s ≤ m
          · simp [h1]; omega
          · by_cases h2 : s = m + 1 <;> simp [h1, h2] <;> omega
      rw [e, goK_or, ih (by omega) c hc, hpart (m + 1) hm c hc]
      rfl
  have hall : ∀ c ∈ rootChildren 11 A q2 C2,
      goK 11 A q2 C1 C2 bn (fun _ _ => true) F c [] = false := by
    intro c hc
    have e1 : leafUpTo A q2 C1 C2 bn b M (M - 1) =
        fun st' key' => goK 11 A q2 C1 C2 bn (fun _ _ => true) b st' key' := by
      funext st key
      unfold leafUpTo
      rw [goK_key 11 A q2 C1 C2 bn b st key []]
      have : shardOf st.y st.P % M ≤ M - 1 := by
        have := Nat.mod_lt (shardOf st.y st.P) hM
        omega
      simp only [this, decide_true, Bool.true_and]
      rfl
    have := hup (M - 1) (by omega) c hc
    rw [e1, ← goK_add, Nat.sub_add_cancel hbF] at this
    exact this
  unfold search
  apply anyIdx_all
  intro c hc i
  rw [goK_key 11 A q2 C1 C2 bn F c [i] []]
  exact hall c hc

end E11
end SuperpermLowerBounds
