import LowerBounds.SSearch
import LB11.Engine

/-!
# The table of used classes

`Inv tab T`: the table `tab` (open addressing with linear probing, `0` = empty slot) holds exactly the numbers `x`
with `Tr.mem T x = true`, and each such number is reached from its first slot `hN x` without passing an empty slot.
Nothing is assumed about the tree `T` or about the hash function.
-/

namespace SuperpermLowerBounds
namespace E11

open S

theorem ble_dec (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  cases h : Nat.ble a b
  · have : ¬ a ≤ b := fun h2 => by rw [Nat.ble_eq_true_of_le h2] at h; cases h
    simp [this]
  · simp [Nat.le_of_ble_eq_true h]

theorem beq_dec (a b : Nat) : Nat.beq a b = decide (a = b) := by
  cases h : Nat.beq a b
  · have : ¬ a = b := fun h2 => by rw [h2, Nat.beq_refl] at h; cases h
    simp [this]
  · simp [Nat.eq_of_beq_eq_true h]

/-- The tree with `c` added answers like the tree, plus `c` (for every tree, ordered or not). -/
theorem Tr.mem_ins : ∀ (T : Tr) (c x : Nat), Tr.mem (Tr.ins T c) x = (Tr.mem T x || Nat.beq x c)
  | .leaf, c, x => by
    rw [Tr.ins_leaf, Tr.mem_node]
    simp only [Tr.mem_leaf, Bool.false_or, ble_dec, beq_dec]
    by_cases h1 : c ≤ x <;> by_cases h2 : x ≤ c <;> by_cases h3 : x = c <;> simp [h1, h2, h3] <;> omega
  | .node l key r, c, x => by
    rw [Tr.ins_node, Tr.mem_node]
    have il := Tr.mem_ins l c x
    have ir := Tr.mem_ins r c x
    cases h1 : Nat.ble key c with
    | true =>
      show Tr.mem (.node l key (Tr.ins r c)) x = _
      rw [Tr.mem_node, ir]
      have hk : key ≤ c := Nat.le_of_ble_eq_true h1
      simp only [ble_dec, beq_dec] at *
      by_cases h2 : key ≤ x <;> by_cases h3 : x ≤ key <;> by_cases h4 : x = c <;>
        simp [h2, h3, h4] <;> omega
    | false =>
      show Tr.mem (.node (Tr.ins l c) key r) x = _
      rw [Tr.mem_node, il]
      have hk : ¬ key ≤ c := fun h => by rw [Nat.ble_eq_true_of_le h] at h1; cases h1
      simp only [ble_dec, beq_dec] at *
      by_cases h2 : key ≤ x <;> by_cases h3 : x ≤ key <;> by_cases h4 : x = c <;>
        simp [h2, h3, h4] <;> omega

/-- Slot `j` of the probe sequence that begins at `h`. -/
def slot (h j : Nat) : Nat := (h + j) % SZ

/-- The first slot of a number. -/
def hN (x : Nat) : Nat := hidx (UInt64.ofNat x)

theorem SZ_eq : SZ = 262144 := rfl

theorem hidx_lt (c : UInt64) : hidx c < SZ := by
  unfold hidx
  rw [UInt64.toNat_shiftRight, SZ_eq, Nat.shiftRight_eq_div_pow]
  have := UInt64.toNat_lt (c * 0x9E3779B97F4A7C15)
  have e : (46 : UInt64).toNat % 64 = 46 := rfl
  rw [e]
  have e2 : (2 : Nat) ^ 46 = 70368744177664 := rfl
  have e3 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  rw [e2]
  rw [e3] at this
  omega

theorem hN_lt (x : Nat) : hN x < SZ := hidx_lt _

theorem slot_lt (h j : Nat) : slot h j < SZ := Nat.mod_lt _ (by decide)

/-- The table holds the numbers of the tree. -/
structure Inv (tab : Array Nat) (T : Tr) : Prop where
  size : tab.size = SZ
  sound : ∀ s, s < SZ → tab.getD s 0 ≠ 0 → Tr.mem T (tab.getD s 0) = true
  complete : ∀ x, Tr.mem T x = true → x ≠ 0 ∧ ∃ j, j < SZ ∧ tab.getD (slot (hN x) j) 0 = x ∧
    ∀ i, i < j → tab.getD (slot (hN x) i) 0 ≠ 0

theorem next_slot (h t : Nat) : (if slot h t + 1 == SZ then 0 else slot h t + 1) = slot h (t + 1) := by
  unfold slot
  rw [SZ_eq]
  by_cases e : (h + t) % 262144 + 1 = 262144
  · rw [if_pos (by simp only [beq_iff_eq]; omega)]
    omega
  · rw [if_neg (by simp only [beq_iff_eq]; omega)]
    omega

/-- What the probe finds. -/
theorem probe_spec (tab : Array Nat) (c h : Nat) : ∀ (fuel t : Nat), t + fuel = SZ →
    probe tab c fuel (slot h t) < SZ →
    ∃ j, t ≤ j ∧ j < SZ ∧ probe tab c fuel (slot h t) = slot h j ∧
      (tab.getD (slot h j) 0 = 0 ∨ tab.getD (slot h j) 0 = c) ∧
      ∀ i, t ≤ i → i < j → tab.getD (slot h i) 0 ≠ 0 ∧ tab.getD (slot h i) 0 ≠ c := by
  intro fuel
  induction fuel with
  | zero =>
    intro t _ hr
    exact absurd hr (by unfold probe; exact Nat.lt_irrefl _)
  | succ fuel ih =>
    intro t ht hr
    unfold probe at hr ⊢
    by_cases hv : (tab.getD (slot h t) 0 == 0 || tab.getD (slot h t) 0 == c) = true
    · rw [if_pos hv]
      refine ⟨t, Nat.le_refl _, by omega, rfl, ?_, fun i h1 h2 => absurd h2 (by omega)⟩
      simp only [Bool.or_eq_true, beq_iff_eq] at hv
      exact hv
    · rw [if_neg hv] at hr ⊢
      rw [next_slot] at hr ⊢
      obtain ⟨j, hj1, hj2, hj3, hj4, hj5⟩ := ih (t + 1) (by omega) hr
      refine ⟨j, by omega, hj2, hj3, hj4, ?_⟩
      intro i hi1 hi2
      by_cases e : i = t
      · subst e
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hv
        exact hv
      · exact hj5 i (by omega) hi2

theorem slot_zero {h : Nat} (hh : h < SZ) : slot h 0 = h := by
  unfold slot
  rw [Nat.add_zero, Nat.mod_eq_of_lt hh]

theorem slot_inj {h i j : Nat} (hi : i < SZ) (hj : j < SZ) (e : slot h i = slot h j) : i = j := by
  unfold slot at e
  rw [SZ_eq] at e hi hj
  omega

/-- The probe of the engine, as used by `walkE`. -/
theorem probe_hN (tab : Array Nat) (c : Nat) (hr : probe tab c SZ (hN c) < SZ) :
    ∃ j, j < SZ ∧ probe tab c SZ (hN c) = slot (hN c) j ∧
      (tab.getD (slot (hN c) j) 0 = 0 ∨ tab.getD (slot (hN c) j) 0 = c) ∧
      ∀ i, i < j → tab.getD (slot (hN c) i) 0 ≠ 0 ∧ tab.getD (slot (hN c) i) 0 ≠ c := by
  have e := slot_zero (hN_lt c)
  have hr' : probe tab c SZ (slot (hN c) 0) < SZ := by rw [e]; exact hr
  obtain ⟨j, _, hj2, hj3, hj4, hj5⟩ := probe_spec tab c (hN c) SZ 0 (by omega) hr'
  rw [e] at hj3
  exact ⟨j, hj2, hj3, hj4, fun i hi => hj5 i (Nat.zero_le _) hi⟩

/-- Membership by the probe. -/
theorem lookup {tab : Array Nat} {T : Tr} {c : Nat} (hI : Inv tab T) (hc : c ≠ 0)
    (hr : probe tab c SZ (hN c) < SZ) :
    (tab.getD (probe tab c SZ (hN c)) 0 = c ↔ Tr.mem T c = true) ∧
    (Tr.mem T c = false → tab.getD (probe tab c SZ (hN c)) 0 = 0) := by
  obtain ⟨j, hj, hjr, hj4, hj5⟩ := probe_hN tab c hr
  rw [hjr]
  have key : Tr.mem T c = true → tab.getD (slot (hN c) j) 0 = c := by
    intro hm
    obtain ⟨_, j', hj', hx, hbefore⟩ := hI.complete c hm
    rcases Nat.lt_trichotomy j' j with h | h | h
    · exact absurd hx (hj5 j' h).2
    · rw [← h]; exact hx
    · rcases hj4 with h0 | h0
      · exact absurd h0 (hbefore j h)
      · exact h0
  refine ⟨⟨fun h => ?_, key⟩, fun hm => ?_⟩
  · have := hI.sound _ (slot_lt _ _) (by rw [h]; exact hc)
    rw [h] at this
    exact this
  · rcases hj4 with h0 | h0
    · exact h0
    · have := hI.sound _ (slot_lt _ _) (by rw [h0]; exact hc)
      rw [h0, hm] at this
      cases this

theorem getD_set (tab : Array Nat) (r s v : Nat) (hr : r < tab.size) :
    (tab.setIfInBounds r v).getD s 0 = if r = s then v else tab.getD s 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases e : r = s
  · rw [if_pos e, if_pos hr, if_pos e]
    rfl
  · rw [if_neg e, if_neg e]

/-- Putting a new number into the empty slot that the probe found. -/
theorem inv_ins {tab : Array Nat} {T : Tr} {c : Nat} (hI : Inv tab T) (hc : c ≠ 0)
    (hr : probe tab c SZ (hN c) < SZ) (hm : Tr.mem T c = false) :
    Inv (tab.setIfInBounds (probe tab c SZ (hN c)) c) (Tr.ins T c) := by
  obtain ⟨j, hj, hjr, hj4, hj5⟩ := probe_hN tab c hr
  have h0 : tab.getD (slot (hN c) j) 0 = 0 := by
    rw [← hjr]
    exact (lookup hI hc hr).2 hm
  rw [hjr]
  have hsz : slot (hN c) j < tab.size := by rw [hI.size]; exact slot_lt _ _
  refine ⟨by rw [Array.size_setIfInBounds, hI.size], ?_, ?_⟩
  · intro s hs hne
    rw [getD_set _ _ _ _ hsz] at hne ⊢
    rw [Tr.mem_ins]
    by_cases e : slot (hN c) j = s
    · rw [if_pos e]
      simp
    · rw [if_neg e] at hne ⊢
      rw [hI.sound s hs hne, Bool.true_or]
  · intro x hx
    rw [Tr.mem_ins] at hx
    by_cases ex : x = c
    · subst ex
      refine ⟨hc, j, hj, ?_, ?_⟩
      · rw [getD_set _ _ _ _ hsz, if_pos rfl]
      · intro i hi
        rw [getD_set _ _ _ _ hsz]
        have : slot (hN x) j ≠ slot (hN x) i := fun e => by
          have := slot_inj (Nat.lt_trans hi hj) hj e.symm
          omega
        rw [if_neg this]
        exact (hj5 i hi).1
    · have hx' : Tr.mem T x = true := by
        cases h1 : Tr.mem T x
        · rw [h1, Bool.false_or] at hx
          exact absurd (Nat.eq_of_beq_eq_true hx) ex
        · rfl
      obtain ⟨hx0, j', hj', hxj, hbefore⟩ := hI.complete x hx'
      refine ⟨hx0, j', hj', ?_, ?_⟩
      · rw [getD_set _ _ _ _ hsz]
        have : slot (hN c) j ≠ slot (hN x) j' := fun e => by
          rw [e, hxj] at h0
          exact hx0 h0
        rw [if_neg this, hxj]
      · intro i hi
        rw [getD_set _ _ _ _ hsz]
        have : slot (hN c) j ≠ slot (hN x) i := fun e => by
          rw [e] at h0
          exact hbefore i hi h0
        rw [if_neg this]
        exact hbefore i hi

/-- Emptying the slot again gives the table back. -/
theorem set_restore (tab : Array Nat) (r c : Nat) (hr : r < tab.size) (h0 : tab.getD r 0 = 0) :
    (tab.setIfInBounds r c).setIfInBounds r 0 = tab := by
  apply Array.ext_getElem?
  intro i
  rw [Array.getElem?_setIfInBounds, Array.getElem?_setIfInBounds, Array.size_setIfInBounds]
  by_cases e : r = i
  · subst e
    rw [if_pos rfl, if_pos hr]
    rw [Array.getD_eq_getD_getElem?] at h0
    rw [Array.getElem?_eq_getElem hr] at h0 ⊢
    simp only [Option.getD_some] at h0
    rw [h0]
  · rw [if_neg e, if_neg e]

/-- The empty table holds the empty tree. -/
theorem inv_empty : Inv (Array.replicate SZ 0) Tr.leaf := by
  refine ⟨Array.size_replicate, ?_, ?_⟩
  · intro s hs hne
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, if_pos hs] at hne
    exact absurd rfl hne
  · intro x hx
    rw [Tr.mem_leaf] at hx
    cases hx

end E11
end SuperpermLowerBounds
