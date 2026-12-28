import Planned
import Fast7.Train
import Safe

namespace SuperpermLowerBounds.Seven.Ports.Train
open Diagram
open PS (TRow)

theorem coords {code : Array Line} {i j : ℕ} (a : i < code.size) (b : j ≤ 4) :
    addr code j i < (compile code).size ∧
    (compile code)[addr code j i]! =
      { code[i]! with left := nextLight code j code[i]!.left } := by
  have pos : 0 < code.size := by omega
  have up : addr code j i < code.size * 5 := by
    unfold addr
    have := Nat.mul_le_mul_right code.size b
    omega
  have lt : addr code j i < (compile code).size := by simpa [compile] using up
  have d : addr code j i / code.size = j := by
    rw [addr,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt a,zero_add]
  have r : addr code j i % code.size = i := by simp [addr,Nat.mod_eq_of_lt a]
  refine ⟨lt,?_⟩
  rw [getElem!_pos (compile code) (addr code j i) lt]
  unfold compile at lt ⊢
  rw [Array.getElem_ofFn lt]
  simp only [r,d]

theorem unmask {l : Line} {p n : ℕ} (h : (action l p 0).mask / 2^n % 2 = 1) :
    p ≠ 1 ∧ n ≠ 4 ∧ l.left.mask / 2^n % 2 = 1 := by
  have a : p ≠ 1 := by
    intro e
    simp [e,action,screen] at h
  have bit : (action l p 0).mask.testBit n = true := by simpa [Nat.testBit_eq_decide_div_mod_eq] using h
  simp only [action,screen,beq_iff_eq,a,↓reduceIte,Nat.testBit_and,Bool.and_eq_true] at bit
  refine ⟨a,?_,?_⟩
  · intro hn
    subst n
    exact absurd bit.2 (by decide)
  simpa [Nat.testBit_eq_decide_div_mod_eq] using bit.1

theorem short_live {m n : ℕ} (bit : m / 2^n % 2 = 1) (lt : n < 4) :
    (m &&& 15) ≠ 0 := by
  have b : m.testBit n = true := by simpa [Nat.testBit_eq_decide_div_mod_eq] using bit
  have c : Nat.testBit 15 n = true := by
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> decide
  intro e
  have z : (m &&& 15).testBit n = true := by rw [Nat.testBit_and,b,c]; rfl
  simp [e] at z

variable {enc : List ℕ → ℕ} {code : Array Line} {fg nt tp f i p j : ℕ}
    {q : List ℕ} {ts : List TRow}

theorem awake (tr : Planned enc code fg nt tp f i p q ts) (ok : Safe j ts) (small : j ≤ 4) :
    live code i (4-j) = true := by
  induction tr generalizing j with
  | @hit _ i _ _ _ _ now =>
      cases 4-j <;> simp only [live,now,Bool.true_or]
  | @move f i p q k v R ts inside gate tag length allow later ih =>
      rw [Safe] at ok
      by_cases lit : k = 0
      · subst k
        have h := unmask allow
        have b := ok.1 rfl
        rw [show 4-j = (3-j)+1 by omega,live]
        simp only [Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne]
        by_cases full : R.length = 5
        · right
          have bit : code[i]!.left.mask.testBit 5 = true := by
            simpa [Nat.testBit_eq_decide_div_mod_eq,full] using h.2.2
          have saf : Safe (j+1) ts := by simpa [full] using ok.2
          have z := ih saf (by omega)
          rw [show 4-(j+1) = 3-j by omega] at z
          exact ⟨bit,by simpa [action,screen,full] using z⟩
        left
        right
        exact short_live h.2.2 (by omega)
      have ne : code[i]!.right.mask ≠ 0 := by
        intro z
        simp [action,lit,z] at allow
      cases 4-j <;> simp [live,ne]

theorem go {a : Action} {n : ℕ} (small : j < 4) (length : n ≤ 5)
    (bit : a.mask / 2^n % 2 = 1) (reach : n = 5 → live code a.dest[0]! (3-j) = true) :
    (nextLight code j a).mask / 2^n % 2 = 1 ∧
    (nextLight code j a).dest[5-n]! = addr code (if n = 5 then j+1 else 0) a.dest[5-n]! := by
  have full : n = 5 → a.mask.testBit 5 = true := by
    intro e
    simpa [Nat.testBit_eq_decide_div_mod_eq,e] using bit
  rw [nextLight,ite_eq_right (not_le_of_gt small)]
  split
  · dsimp only
    by_cases h : live code a.dest[0]! (3-j) = true
    · rw [ite_eq_left h]
      refine ⟨bit,?_⟩
      have g : 5-n < 6 := by omega
      dsimp only
      rw [getElem!_pos _ _ (by simpa using g),Array.getElem_ofFn]
      by_cases h : n = 5
      · simp [h]
      have h' : 5-n ≠ 0 := by omega
      simp [h,h',addr]
    rw [ite_eq_right h]
    have z : n ≠ 5 := fun e => h (reach e)
    have o : a.mask.testBit n = true := by simpa [Nat.testBit_eq_decide_div_mod_eq] using bit
    have t : Nat.testBit 31 n = true := by
      have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl <;> decide
    have b : (a.mask &&& 31).testBit n = true := by rw [Nat.testBit_and,o,t]; rfl
    exact ⟨by simpa [Nat.testBit_eq_decide_div_mod_eq] using b,by simp [z,addr]⟩
  rename_i h
  have z : n ≠ 5 := fun e => h (full e)
  exact ⟨bit,by simp [z,addr]⟩

theorem lift (tr : Planned enc code fg nt tp f i p q ts) (ok : Safe j ts) (small : j ≤ 4) :
    Planned enc (compile code) fg nt tp f (addr code j i) p q ts := by
  induction tr generalizing j with
  | hit inside now =>
      obtain ⟨u,v⟩ := coords inside small
      exact Planned.hit u (by rw [v]; exact now)
  | @move f i p q k v R ts inside gate tag length allow later ih =>
      obtain ⟨u,w⟩ := coords inside small
      rw [Safe] at ok
      refine Planned.move u (by rw [w]; exact gate) tag length ?_ ?_
      · rw [w]
        by_cases lit : k = 0
        · subst k
          obtain ⟨a,b,c⟩ := unmask allow
          have d := go (code:=code) (a:=code[i]!.left) (ok.1 rfl) length c (by
            intro eq
            have saf : Safe (j+1) ts := by simpa [eq] using ok.2
            have z := awake later saf (by have := ok.1 rfl; omega)
            rw [show 4-(j+1) = 3-j by omega] at z
            simpa [action,screen,eq] using z)
          exact light_bit _ length b a d.1
        simpa [action,lit] using allow
      rw [w]
      by_cases lit : k = 0
      · subst k
        have b := ok.1 rfl
        have a := unmask allow
        have d := go (code:=code) (a:=code[i]!.left) b length a.2.2 (by
          intro eq
          have saf : Safe (j+1) ts := by simpa [eq] using ok.2
          have z := awake later saf (by omega)
          rw [show 4-(j+1) = 3-j by omega] at z
          simpa [action,screen,eq] using z)
        have saf : Safe (if R.length = 5 then j+1 else 0) ts := by simpa using ok.2
        have z := ih saf (by split <;> omega)
        simp only [action,ite_true,screen,d.2] at z ⊢
        exact z
      have saf : Safe 0 ts := by simpa [lit] using ok.2
      simpa [action,lit,addr] using ih saf (by decide)

end SuperpermLowerBounds.Seven.Ports.Train
