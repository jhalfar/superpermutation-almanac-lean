/-!
# A fast compiled window search for 11 symbols

The same search as `S.search 11 …` of `SSearch.lean`, written for speed:

* codes are `UInt64` (11 hexadecimal digits, below `2 ^ 44`), with the arithmetic of `SSearch.lean` on constants;
* the set of used classes is one table (`Array Nat`, open addressing with linear probing) that is updated in place
  and restored on the way back, instead of a persistent tree per state;
* the result is the table itself: the search below a state returns the table it was given when it finds nothing,
  and the empty array when it finds a violating window, runs out of fuel or cannot place a class (`#[]` = "maybe").

`Sound.lean` and `Final.lean` prove: if the search returns a non-empty table, the search of `SSearch.lean` finds nothing.
This file imports nothing.
-/

namespace SuperpermLowerBounds
namespace E11

/-- Number of slots of the table of used classes. -/
def SZ : Nat := 262144

/-- The constants of a certificate. -/
structure Par where
  A : Nat
  q2 : Nat
  C1 : Nat
  C2 : Nat
  bn : Nat
  /-- the fuel at which the search is cut into parts (`0`: not cut) -/
  cut : Nat
  /-- number of parts -/
  M : Nat
  /-- the part searched here -/
  j : Nat

/-- The exit of a block: the last digit moves to the front (`exc 11`). -/
@[inline] def excE (c : UInt64) : UInt64 := (c % 16) * 1099511627776 + c / 16

/-- The door: the first two digits move to the end, in reverse order (`doorc 11`). -/
@[inline] def doorcE (x : UInt64) : UInt64 :=
  (x % 68719476736) * 256 + ((x / 68719476736) % 16) * 16 + x / 1099511627776

/-- `Nat.log2` of a number below `2 ^ 64`, by halving the range six times. -/
@[inline] def lg1 (t : UInt64) : UInt64 := if 2 ≤ t then 1 else 0
@[inline] def lg2 (t : UInt64) : UInt64 := if 4 ≤ t then 2 + lg1 (t / 4) else lg1 t
@[inline] def lg4 (t : UInt64) : UInt64 := if 16 ≤ t then 4 + lg2 (t / 16) else lg2 t
@[inline] def lg8 (t : UInt64) : UInt64 := if 256 ≤ t then 8 + lg4 (t / 256) else lg4 t
@[inline] def lg16 (t : UInt64) : UInt64 := if 65536 ≤ t then 16 + lg8 (t / 65536) else lg8 t
@[inline] def lg32 (t : UInt64) : UInt64 := if 4294967296 ≤ t then 32 + lg16 (t / 4294967296) else lg16 t

/-- The position of the digit 11 (`pos 11`): the same operations on bits. -/
@[inline] def posE (c : UInt64) : UInt64 :=
  lg32 (((((c ^^^ 0xBBBBBBBBBBBBBBBB) &&& 0x7777777777777777) + 0x7777777777777777 |||
    (c ^^^ 0xBBBBBBBBBBBBBBBB)) &&& 0x8888888888888888) ^^^ 0x8888888888888888) / 4

/-- The digits rotated to the left by `i ≤ 11` digits (`rotl 11`). -/
@[inline] def rotlE (c i : UInt64) : UInt64 :=
  (c % ((1 : UInt64) <<< (4 * (11 - i)))) * ((1 : UInt64) <<< (4 * i)) + c / ((1 : UInt64) <<< (4 * (11 - i)))

/-- The class name (`canon 11`). -/
@[inline] def canonE (c : UInt64) : UInt64 :=
  let p := posE c
  rotlE c (if 10 ≤ p then 0 else 10 - p)

/-- The first slot of a class. -/
@[inline] def hidx (c : UInt64) : Nat := ((c * 0x9E3779B97F4A7C15) >>> 46).toNat

/-- Linear probing from slot `i`: the first slot that is empty or holds `c`; `SZ` if none within `fuel` slots. -/
def probe (tab : Array Nat) (c : Nat) : Nat → Nat → Nat
  | 0, _ => SZ
  | fuel + 1, i =>
    let v := tab.getD i 0
    if v == 0 || v == c then i else probe tab c fuel (if i + 1 == SZ then 0 else i + 1)

/-- The part that a state at the cut belongs to (any function of the exit and the score would do). -/
def shardOf (y P : Nat) : Nat := (y * 11400714819323198485 + P * 2654435761) / 4294967296

/-- A state at the cut that belongs to another part. -/
def cutOut (p : Par) (fuel : Nat) (y : UInt64) (P : Nat) : Bool :=
  Nat.beq fuel p.cut && !Nat.beq (shardOf y.toNat P % p.M) p.j

mutual

/-- The search below the state `(y, P, N, f)` with fuel `fuel`; `tab` holds its used classes. -/
def goE (p : Par) (fuel : Nat) (y : UInt64) (P N f : Nat) (tab : Array Nat) : Array Nat :=
  match fuel with
  | 0 => #[]
  | fuel + 1 =>
    bif cutOut p (fuel + 1) y P then tab else
    bif Nat.beq f 2 && !Nat.ble (N + p.C1) (P + p.bn) then #[]
    else
      let base := (y % 4294967296) * 4096
      let a := y / 1099511627776
      let b := (y / 68719476736) % 16
      let c := (y / 4294967296) % 16
      let tab := walkE p fuel P N f 10 (base + (a * 256 + b * 16 + c)) tab
      if tab.size == 0 then tab else
      let tab := walkE p fuel P N f 10 (base + (a * 256 + c * 16 + b)) tab
      if tab.size == 0 then tab else
      let tab := walkE p fuel P N f 10 (base + (b * 256 + a * 16 + c)) tab
      if tab.size == 0 then tab else
      let tab := walkE p fuel P N f 10 (base + (b * 256 + c * 16 + a)) tab
      if tab.size == 0 then tab else
      let tab := walkE p fuel P N f 10 (base + (c * 256 + a * 16 + b)) tab
      if tab.size == 0 then tab else
      walkE p fuel P N f 10 (base + (c * 256 + b * 16 + a)) tab
termination_by (fuel, 0, 0)

/-- The pieces that begin with the block of entry `D` (`walk`); `n` blocks may still be added. -/
def walkE (p : Par) (fuel P N f : Nat) (n : Nat) (D : UInt64) (tab : Array Nat) : Array Nat :=
  match n with
  | 0 => tab
  | n + 1 =>
    let c := (canonE D).toNat
    bif Nat.beq c 0 then #[] else
    let s := probe tab c SZ (hidx (canonE D))
    bif Nat.ble SZ s then #[] else
    bif Nat.beq (tab.getD s 0) c then tab else
    let tab := tab.setIfInBounds s c
    let x := excE D
    let tab := kidE p fuel P N f n x tab
    if tab.size == 0 then tab else
    let tab := walkE p fuel P N f n (doorcE x) tab
    if tab.size == 0 then tab else tab.setIfInBounds s 0
termination_by (fuel, 2, n)

/-- The state after a piece of deficit `d` whose last block has exit `x` (`kid`), searched at once. -/
def kidE (p : Par) (fuel P N f d : Nat) (x : UInt64) (tab : Array Nat) : Array Nat :=
  bif Nat.beq d 0 then
    (bif Nat.beq f 1 then tab else goE p fuel x P (N + p.q2) 0 tab)
  else bif Nat.ble (N + p.q2 + p.C2) (P + p.A * d) then tab
  else bif Nat.beq f 0 then
    (bif Nat.ble N P then tab
      else goE p fuel x (P + p.A * d) (N + p.q2) (bif Nat.ble 2 d then 2 else 1) tab)
  else goE p fuel x (P + p.A * d) (N + p.q2) (bif Nat.ble 2 d then 2 else f) tab
termination_by (fuel, 1, 0)

end

/-- The engine run of part `j` of `M`, cut at fuel `b`, from the first piece (`idc 11 = 0x123456789AB`,
empty table). `true`: the part finds nothing. -/
def partOk (A q2 C1 C2 bn F b M j : Nat) : Bool :=
  (walkE ⟨A, q2, C1, C2, bn, b, M, j⟩ F 0 0 1 10 0x123456789AB (Array.replicate SZ 0)).size != 0

end E11
end SuperpermLowerBounds
