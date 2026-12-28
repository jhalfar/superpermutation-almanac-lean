import Seven.Diagram

namespace SuperpermLowerBounds.Seven.Ports
open Diagram

/- The incoming light link cannot precede a row of length five.
A previous row with one hole cannot be followed by a light link.
The bit numbers for the six row lengths are zero through five. -/
@[inline] def screen (prev : Nat) (a : Action) : Action :=
  ⟨if prev == 1 then 0 else a.mask &&& 47, a.dest⟩

@[inline] def action (l : Line) (prev e : Nat) :=
  if e = 0 then screen prev l.left else l.right

/-- Follow just the geometric walk. Values of the arithmetic cuts have
already been folded into the diagram. -/
@[specialize] def visit (ci nxt : Nat → Nat) (s3 s4 : Nat → List Nat) (kb : Nat)
    (code : Array Line) (js : Bool) (fg nt tp : Nat) :
    Nat → Nat → Nat → Nat → ByteArray → ByteArray
  | 0, _, _, _, _ => ByteArray.empty
  | fuel + 1, i, q, prev, B =>
    let l := code[i]!
    if l.bad then ByteArray.empty
    else if fuel != fg || (q + 8192 * l.d) % nt == tp then
      let cq := ci (nxt q)
      let a := screen prev l.left
      let a' := l.right
      let B1 :=
        if a.mask != 0 then
          PS.all (fun D B' => KS.walkG ci nxt
            (fun h e B'' => visit ci nxt s3 s4 kb code js fg nt tp fuel a.dest[h]! e h B'')
            kb (K16.jsM js ci cq D a.mask) D B') (s3 q) B
        else B
      if B1.size == 0 then B1
      else if a'.mask != 0 then
        PS.all (fun D B' => KS.walkG ci nxt
          (fun h e B'' => visit ci nxt s3 s4 kb code js fg nt tp fuel a'.dest[h]! e h B'')
          kb (K16.jsM js ci cq D a'.mask) D B') (s4 q) B1
      else B1
    else B

end SuperpermLowerBounds.Seven.Ports
