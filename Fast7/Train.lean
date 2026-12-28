import Fast7.Packed

/- Fold the ban on four interior full rows into the arithmetic diagram.
   The recursive checker, initial positions and gate partitions are unchanged.
   State i + j * size means j successive full rows with a light incoming seam.
   A paid seam resets j even if its target is full. -/
namespace SuperpermLowerBounds.Seven.Ports.Train
open Diagram

def addr (code : Array Line) (j i : Nat) : Nat := i + j * code.size

/-- Can the forced suffix of full light rows reach a point with another
    option, or the end of the crossing, in the next n light steps? -/
def live (code : Array Line) (i : Nat) : Nat → Bool
  | 0 => code[i]!.bad || code[i]!.right.mask != 0
  | k+1 =>
    let l := code[i]!
    let a := l.left
    l.bad || l.right.mask != 0 || (a.mask &&& 15) != 0 ||
      (a.mask.testBit 5 && live code a.dest[0]! k)

def nextLight (code : Array Line) (j : Nat) (a : Action) : Action :=
  if j ≥ 4 then ⟨0,#[]⟩
  else if a.mask.testBit 5 then
    let dest := a.dest[0]!
    if live code dest (3-j) then
      ⟨a.mask, Array.ofFn (n:=6) fun h =>
        if h.val == 0 then addr code (j+1) dest else a.dest[h.val]!⟩
    else ⟨a.mask &&& 31, a.dest⟩
  else a

def compile (code : Array Line) : Array Line :=
  Array.ofFn (n:=code.size * 5) fun z =>
    let l := code[z.val % code.size]!
    { l with left := nextLight code (z.val / code.size) l.left }

end SuperpermLowerBounds.Seven.Ports.Train
