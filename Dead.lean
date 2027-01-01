import Fin

/-! Starts that die out by themselves, and lemmas that put the parts of a certificate together. -/
namespace N7
open SuperpermLowerBounds Hunter PreimageChain IntervalBound
set_option exponentiation.threshold 40000
set_option linter.deprecated false

theorem rings_cat {X : Nat → Prop} {a b c : Nat} (h : ∀ r, a ≤ r → r < b → X r) (k : ∀ r, b ≤ r → r < c → X r) :
    ∀ r, a ≤ r → r < c → X r := by
  intro r h1 h2
  by_cases q : r < b
  · exact h r h1 q
  · exact k r (by omega) h2
theorem rings_all {X : Nat → Prop} (h : ∀ r, 0 ≤ r → r < 840 → X r) : ∀ r < 840, X r := fun r hr => h r (Nat.zero_le _) hr
theorem one_ring {X : Nat → Prop} {a : Nat} (h : X a) : ∀ r, a ≤ r → r < a+1 → X r := by
  intro r h1 h2
  have : r = a := by omega
  subst this; exact h
theorem places {ms : Nat} {js : List Nat} {X : Nat → Prop} {A B : Prop} (c : all (fun j => or (Nat.testBit ms j) (js.any (Nat.beq j))) 6 = true)
    (h : ∀ j ∈ js, A → B → X j) : ∀ j < 6, Nat.testBit ms j = false → A → B → X j := by
  intro j hj no
  rcases or_t.mp (all_ok c j hj) with q|q
  · rw [no] at q; contradiction
  · obtain ⟨i,hi,e⟩ := List.any_eq_true.mp q
    have e := beq_t.mp e
    subst e; exact h _ hi

noncomputable section
/-- no walk that goes on reaches the target -/
def deadC (b T : Nat) (p : List Nat) (U u y : Nat) : Bool :=
  and (chkS b 0 U u y p) (and (Nat.ble (Nat.succ U) (Nat.pow 2 720)) (and (Nat.ble (Nat.succ u) (Nat.pow 2 20)) (and (Nat.ble (Nat.succ y) 5040)
    (rightC b T 0 0 0 U u 1 y [] (nat_lit 2147483647)))))
end

theorem deadC_ok {M b T : Nat} {p : List Nat} {U u y : Nat} (h0 : 0 < b) (hb : b ≤ 100) (h : deadC b T p U u y = true) (Q : Nat → Prop)
    (hT : ∀ k, Q k → ∀ t : Int, 720 * b + (6*b-50) * ((k:Int) - M) ≤ k * t → (T:Int) ≤ t) : Dead M b Q p := by
  unfold deadC at h
  obtain ⟨h1,h⟩ := and_t.mp h
  obtain ⟨h2,h⟩ := and_t.mp h
  obtain ⟨h3,h⟩ := and_t.mp h
  obtain ⟨h4,h⟩ := and_t.mp h
  have good := right_ok (b := b) (B := 0) (by decide) (by decide) h0 (by omega) (ble_t.mp h2) (ble_t.mp h3) (by decide) (ble_t.mp h4)
    one_part (fa_cons h fa_nil)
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
      · rw [pE E]; exact hT _ hq _ st.big)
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

end N7
