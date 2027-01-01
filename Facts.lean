import Checks
/-! The checks of the tables, by the kernel. -/
namespace N7
set_option maxRecDepth 100000
set_option Elab.async false
theorem part {f : Nat → Bool} (n k : Nat) (h : ∀ j < k, all (fun i => f (Nat.add (Nat.mul n j) i)) n = true) : ∀ x < n*k, f x = true := by
  intro x hx
  have p : 0 < n := by
    rcases Nat.eq_zero_or_pos n with z|z
    · subst z; omega
    · exact z
  have := all_ok (h (x/n) (Nat.div_lt_of_lt_mul hx)) (x%n) (Nat.mod_lt _ p)
  have e : Nat.add (Nat.mul n (x/n)) (x%n) = x := Nat.div_add_mod x n
  rwa [e] at this
theorem tR0 : all (fun i => (chkR trF) (Nat.add (Nat.mul 1260 0) i)) 1260 = true := by decide +kernel
theorem tR1 : all (fun i => (chkR trF) (Nat.add (Nat.mul 1260 1) i)) 1260 = true := by decide +kernel
theorem tR2 : all (fun i => (chkR trF) (Nat.add (Nat.mul 1260 2) i)) 1260 = true := by decide +kernel
theorem tR3 : all (fun i => (chkR trF) (Nat.add (Nat.mul 1260 3) i)) 1260 = true := by decide +kernel
theorem tR : ∀ x < 5040, (chkR trF) x = true := part 1260 4 (by
  intro j hj
  interval_cases j
  · exact tR0
  · exact tR1
  · exact tR2
  · exact tR3
  )
theorem tRb0 : all (fun i => (chkR trB) (Nat.add (Nat.mul 1260 0) i)) 1260 = true := by decide +kernel
theorem tRb1 : all (fun i => (chkR trB) (Nat.add (Nat.mul 1260 1) i)) 1260 = true := by decide +kernel
theorem tRb2 : all (fun i => (chkR trB) (Nat.add (Nat.mul 1260 2) i)) 1260 = true := by decide +kernel
theorem tRb3 : all (fun i => (chkR trB) (Nat.add (Nat.mul 1260 3) i)) 1260 = true := by decide +kernel
theorem tRb : ∀ x < 5040, (chkR trB) x = true := part 1260 4 (by
  intro j hj
  interval_cases j
  · exact tRb0
  · exact tRb1
  · exact tRb2
  · exact tRb3
  )
theorem tP0 : all (fun i => chkP (Nat.add (Nat.mul 2520 0) i)) 2520 = true := by decide +kernel
theorem tP1 : all (fun i => chkP (Nat.add (Nat.mul 2520 1) i)) 2520 = true := by decide +kernel
theorem tP : ∀ x < 5040, chkP x = true := part 2520 2 (by
  intro j hj
  interval_cases j
  · exact tP0
  · exact tP1
  )
theorem tF0 : all (fun i => chkF (Nat.add (Nat.mul 420 0) i)) 420 = true := by decide +kernel
theorem tF1 : all (fun i => chkF (Nat.add (Nat.mul 420 1) i)) 420 = true := by decide +kernel
theorem tF2 : all (fun i => chkF (Nat.add (Nat.mul 420 2) i)) 420 = true := by decide +kernel
theorem tF3 : all (fun i => chkF (Nat.add (Nat.mul 420 3) i)) 420 = true := by decide +kernel
theorem tF4 : all (fun i => chkF (Nat.add (Nat.mul 420 4) i)) 420 = true := by decide +kernel
theorem tF5 : all (fun i => chkF (Nat.add (Nat.mul 420 5) i)) 420 = true := by decide +kernel
theorem tF6 : all (fun i => chkF (Nat.add (Nat.mul 420 6) i)) 420 = true := by decide +kernel
theorem tF7 : all (fun i => chkF (Nat.add (Nat.mul 420 7) i)) 420 = true := by decide +kernel
theorem tF8 : all (fun i => chkF (Nat.add (Nat.mul 420 8) i)) 420 = true := by decide +kernel
theorem tF9 : all (fun i => chkF (Nat.add (Nat.mul 420 9) i)) 420 = true := by decide +kernel
theorem tF10 : all (fun i => chkF (Nat.add (Nat.mul 420 10) i)) 420 = true := by decide +kernel
theorem tF11 : all (fun i => chkF (Nat.add (Nat.mul 420 11) i)) 420 = true := by decide +kernel
theorem tF : ∀ x < 5040, chkF x = true := part 420 12 (by
  intro j hj
  interval_cases j
  · exact tF0
  · exact tF1
  · exact tF2
  · exact tF3
  · exact tF4
  · exact tF5
  · exact tF6
  · exact tF7
  · exact tF8
  · exact tF9
  · exact tF10
  · exact tF11
  )
theorem tB0 : all (fun i => chkB (Nat.add (Nat.mul 420 0) i)) 420 = true := by decide +kernel
theorem tB1 : all (fun i => chkB (Nat.add (Nat.mul 420 1) i)) 420 = true := by decide +kernel
theorem tB2 : all (fun i => chkB (Nat.add (Nat.mul 420 2) i)) 420 = true := by decide +kernel
theorem tB3 : all (fun i => chkB (Nat.add (Nat.mul 420 3) i)) 420 = true := by decide +kernel
theorem tB4 : all (fun i => chkB (Nat.add (Nat.mul 420 4) i)) 420 = true := by decide +kernel
theorem tB5 : all (fun i => chkB (Nat.add (Nat.mul 420 5) i)) 420 = true := by decide +kernel
theorem tB6 : all (fun i => chkB (Nat.add (Nat.mul 420 6) i)) 420 = true := by decide +kernel
theorem tB7 : all (fun i => chkB (Nat.add (Nat.mul 420 7) i)) 420 = true := by decide +kernel
theorem tB8 : all (fun i => chkB (Nat.add (Nat.mul 420 8) i)) 420 = true := by decide +kernel
theorem tB9 : all (fun i => chkB (Nat.add (Nat.mul 420 9) i)) 420 = true := by decide +kernel
theorem tB10 : all (fun i => chkB (Nat.add (Nat.mul 420 10) i)) 420 = true := by decide +kernel
theorem tB11 : all (fun i => chkB (Nat.add (Nat.mul 420 11) i)) 420 = true := by decide +kernel
theorem tB : ∀ x < 5040, chkB x = true := part 420 12 (by
  intro j hj
  interval_cases j
  · exact tB0
  · exact tB1
  · exact tB2
  · exact tB3
  · exact tB4
  · exact tB5
  · exact tB6
  · exact tB7
  · exact tB8
  · exact tB9
  · exact tB10
  · exact tB11
  )
theorem tG0 : all (fun i => chkG (Nat.add (Nat.mul 1260 0) i)) 1260 = true := by decide +kernel
theorem tG1 : all (fun i => chkG (Nat.add (Nat.mul 1260 1) i)) 1260 = true := by decide +kernel
theorem tG2 : all (fun i => chkG (Nat.add (Nat.mul 1260 2) i)) 1260 = true := by decide +kernel
theorem tG3 : all (fun i => chkG (Nat.add (Nat.mul 1260 3) i)) 1260 = true := by decide +kernel
theorem tG : ∀ x < 5040, chkG x = true := part 1260 4 (by
  intro j hj
  interval_cases j
  · exact tG0
  · exact tG1
  · exact tG2
  · exact tG3
  )
/-- the first 720 words name the blocks -/
theorem tI : all (fun x => Nat.beq (NF.bl x 0) x) 720 = true := by decide +kernel
end N7
