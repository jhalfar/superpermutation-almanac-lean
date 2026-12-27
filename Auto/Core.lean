import Cert.WDefs

/-!
# The row search as constants

A state of the search is a function `Nat → Nat → Bool` of the last word and the marks. It reads one table entry by the
word (`St`); the entry (`leafL`) already holds the rows that can follow, with their marks and last words as literals, and
calls the six following states `c0 .. c5` (`c j` follows a row of `j + 1` blocks). This file has the definitions that the
kernel evaluates and the specification of a table (`leafL`, from the word records `wrecT`); no Mathlib.
-/

namespace SuperpermLowerBounds
namespace Auto

open Cert (P138 jsC wrecT)

noncomputable section

abbrev N := Nat → Nat → Bool

inductive W (α : Type) : Type where
  | mk : α → W α

/-- `if c then a else b` and `a && b`, as the recursor. -/
@[reducible] def ite' (c a b : Bool) : Bool := @Bool.rec (fun _ => Bool) b a c
@[reducible] def and' (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) false b a

/-- The state after which nothing can follow. -/
def dead : N := fun _ _ => true

abbrev L6 := N → N → N → N → N → N → Nat → Bool

/-- `T q` applied to the following states. -/
@[reducible] def St (T : Nat → W L6) (c0 c1 c2 c3 c4 c5 : N) : N :=
  fun q B => @W.rec L6 (fun _ => Bool) (fun g => g c0 c1 c2 c3 c4 c5 B) (T q)

/-- The following state of a row of `j + 1` blocks. -/
def pick (c0 c1 c2 c3 c4 c5 : N) (j : Nat) : N :=
  @Nat.rec (fun _ => N) c0 (fun j _ => @Nat.rec (fun _ => N) c1 (fun j _ => @Nat.rec (fun _ => N) c2
    (fun j _ => @Nat.rec (fun _ => N) c3 (fun j _ => @Nat.rec (fun _ => N) c4 (fun _ _ => c5) j) j) j) j) j

/-- The bit of a class. The kernel hashes a literal by its low 64 bits, so the classes that are used early are spread. -/
def bitOf (c : Nat) : Nat := bif Nat.blt c 720 then (287 * c + 100) % 720 else c

/-- The row of one successor: `n` blocks left, `j` blocks behind, `mk` the mask from the current block on, `x` the blocks,
`M` the marks of the blocks behind. -/
def rowS (f : Nat → N) (B : Nat) : Nat → Nat → Nat → Nat → Nat → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → Bool) (fun _ _ _ _ => true)
    (fun _ ih j mk x M =>
      bif Nat.beq mk 0 then true
      else bif Nat.beq (mk % 2) 1 then
        ite' (Nat.beq (Nat.land B (Nat.lor M (2 ^ bitOf (x % 1024)))) 0)
          (bif Nat.beq (mk / 2) 0 then
              f j (x / 1024 % 8192) (Nat.lor B (Nat.lor M (2 ^ bitOf (x % 1024))))
            else and' (f j (x / 1024 % 8192) (Nat.lor B (Nat.lor M (2 ^ bitOf (x % 1024)))))
              (ih (j + 1) (mk / 2) (x / 8388608) (Nat.lor M (2 ^ bitOf (x % 1024)))))
          true
      else ih (j + 1) (mk / 2) (x / 8388608) (Nat.lor M (2 ^ bitOf (x % 1024))))

/-- The rows of the first `n` slots of `x`. -/
def succS (f : Nat → N) (B : Nat) (js : Bool) (cq mk : Nat) : Nat → Nat → Bool :=
  @Nat.rec (fun _ => Nat → Bool) (fun _ => true)
    (fun _ ih x =>
      bif Nat.beq (jsC js cq (x % 1024) mk) 0 then ih (x / P138)
      else and' (rowS f B 6 0 (jsC js cq (x % 1024) mk) (x % P138) 0) (ih (x / P138)))

/-- The entry of word `q` for the light successors with the mask `mk`. -/
def leafL (mk q : Nat) : L6 := fun c0 c1 c2 c3 c4 c5 B =>
  succS (pick c0 c1 c2 c3 c4 c5) B true (wrecT q % 1024) mk 6 (wrecT q / 1024)

/-- The entry of word `q` for the heavy successors with the mask `mk`. -/
def leafH (mk q : Nat) : L6 := fun c0 c1 c2 c3 c4 c5 B =>
  succS (pick c0 c1 c2 c3 c4 c5) B true (wrecT q % 1024) mk 24 (wrecT q / 1024 / 2 ^ 828)

/-! ### Cutting: the calls that a state makes -/

/-- The calls `(j, word, marks)` of a row, in order. -/
def rowK (B : Nat) : Nat → Nat → Nat → Nat → Nat → List (Nat × Nat × Nat) :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → List (Nat × Nat × Nat)) (fun _ _ _ _ => [])
    (fun _ ih j mk x M =>
      bif Nat.beq mk 0 then []
      else bif Nat.beq (mk % 2) 1 then
        bif Nat.beq (Nat.land B (Nat.lor M (2 ^ bitOf (x % 1024)))) 0 then
          (j, x / 1024 % 8192, Nat.lor B (Nat.lor M (2 ^ bitOf (x % 1024)))) ::
            ih (j + 1) (mk / 2) (x / 8388608) (Nat.lor M (2 ^ bitOf (x % 1024)))
        else []
      else ih (j + 1) (mk / 2) (x / 8388608) (Nat.lor M (2 ^ bitOf (x % 1024))))

/-- The calls of the rows of the first `n` slots of `x`. -/
def succK (B : Nat) (js : Bool) (cq mk : Nat) : Nat → Nat → List (Nat × Nat × Nat) :=
  @Nat.rec (fun _ => Nat → List (Nat × Nat × Nat)) (fun _ => [])
    (fun _ ih x => rowK B 6 0 (jsC js cq (x % 1024) mk) (x % P138) 0 ++ ih (x / P138))

/-- Every call of the list answers `true`. -/
def AllK (f : Nat → N) (L : List (Nat × Nat × Nat)) : Prop :=
  @List.rec (Nat × Nat × Nat) (fun _ => Prop) True (fun k _ ih => f k.1 k.2.1 k.2.2 = true ∧ ih) L

/-- `P i` for `lo ≤ i < lo + n`. -/
def AllN (P : Nat → Prop) (lo : Nat) : Nat → Prop :=
  @Nat.rec (fun _ => Prop) True (fun i ih => P (lo + i) ∧ ih)

theorem allN_spec {P : Nat → Prop} {lo : Nat} : ∀ {n : Nat}, AllN P lo n → ∀ i, lo ≤ i → i < lo + n → P i
  | 0, _, i, h1, h2 => absurd h2 (Nat.not_lt.mpr h1)
  | n + 1, h, i, h1, h2 => by
    by_cases hi : i = lo + n
    · rw [hi]; exact h.1
    · exact allN_spec h.2 i h1 (by omega)

end

end Auto
end SuperpermLowerBounds
