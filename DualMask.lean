import Forms22

/- The filter is only used on the transition from ring two to the
   open sequence. The proof never assumes completeness of the table. -/
namespace SuperpermLowerBounds.Seven.Dual
open SeedMask (Word7 Rows7 Batch7)

def image (f : Form) : Batch7 := ((SeedMask.small ++ f.piece).map Prod.snd).flatten
def back (e : Word7) (w : Word7) : Word7 := w.map fun a => e.getD (a-1) 0

def selected (m : Nat × Word7) : Form := forms.getD m.1 ⟨0,0,0,[]⟩
def source (m : Nat × Word7) : Batch7 := (image (selected m)).map (back m.2)

structure Test where
  rows : Nat
  holes : Nat
  bits : List Nat

def make (m : Nat × Word7) : Test :=
  ⟨(selected m).rows,(selected m).holes,(source m).map SeedMask.whereAt⟩

def tests : List Test := moves.map make

def keep (r d z : Nat) : Bool :=
  forms.any fun f => decide (r = f.rows ∧ d = f.holes ∧ z = f.code)

def reject (M : ByteArray) (r d : Nat) (t : Test) : Bool :=
  decide (t.rows ≤ r ∧ t.holes ≤ d ∧ r+t.holes ≤ t.rows+d) && SeedMask.covers M t.bits

def accept (M : ByteArray) (i r d z : Nat) : Bool :=
  if i = 1 ∧ d ≤ 22 then keep r d z || !(tests.any (reject M r d))
  else true
end SuperpermLowerBounds.Seven.Dual
