import LowerBounds.PSearch

namespace SuperpermLowerBounds.Seven.SeedMask
open PS
abbrev Word7 := List Nat
abbrev Batch7 := List Word7
abbrev Rows7 := List (Nat × Batch7)

def line (v : Word7) : Nat → Batch7
  | 0 => []
  | n+1 => v :: line ((v.drop 1).take 5 ++ v.take 1 ++ v.drop 6) n

def small : Rows7 := [
  (0,line [1,2,3,4,5,6,7] 6),
  (0,line [2,3,4,5,1,6,7] 6),
  (0,line [3,4,5,1,2,6,7] 6),
  (0,line [4,5,1,2,3,6,7] 4),
  (0,line [6,4,5,1,3,2,7] 6),
  (0,line [4,5,1,3,6,2,7] 6),
  (0,line [5,1,3,6,4,2,7] 6),
  (0,line [1,3,6,4,5,2,7] 4),
  (0,line [2,1,3,6,5,4,7] 6),
  (0,line [1,3,6,5,2,4,7] 6),
  (0,line [3,6,5,2,1,4,7] 6),
  (0,line [6,5,2,1,3,4,7] 4),
  (0,line [4,6,5,2,3,1,7] 6),
  (0,line [6,5,2,3,4,1,7] 6),
  (0,line [5,2,3,4,6,1,7] 6),
  (0,line [2,3,4,6,5,1,7] 4)]

def medium : Rows7 := [
  (0,line [1,2,3,4,5,6,7] 6),
  (0,line [2,3,4,5,1,6,7] 6),
  (0,line [3,4,5,1,2,6,7] 6),
  (0,line [4,5,1,2,3,6,7] 4),
  (0,line [6,4,5,1,3,2,7] 6),
  (0,line [4,5,1,3,6,2,7] 6),
  (0,line [5,1,3,6,4,2,7] 6),
  (0,line [1,3,6,4,5,2,7] 4),
  (0,line [2,1,3,6,5,4,7] 6),
  (0,line [1,3,6,5,2,4,7] 6),
  (0,line [3,6,5,2,1,4,7] 4),
  (0,line [4,3,6,5,1,2,7] 6),
  (0,line [3,6,5,1,4,2,7] 6),
  (0,line [6,5,1,4,3,2,7] 6),
  (0,line [5,1,4,3,6,2,7] 4),
  (0,line [2,5,1,4,6,3,7] 6),
  (0,line [5,1,4,6,2,3,7] 6),
  (0,line [1,4,6,2,5,3,7] 6),
  (0,line [4,6,2,5,1,3,7] 3),
  (0,line [1,3,4,6,5,7,2] 6),
  (0,line [3,4,6,5,1,2,7] 3)]

def orbit : List Word7 := [[2,1,3,6,5,4,7],[4,6,5,2,3,1,7],[6,4,5,1,3,2,7]]

def shifts : List Word7 := [[1,2,3,4,5,6,7],[1,3,6,5,2,4,7],[3,1,4,6,2,5,7],[1,2,6,3,5,4,7],[1,3,2,6,5,4,7]]

def rename (e w : Word7) : Word7 := w.map fun a => e.idxOf a + 1

def pack (w : Word7) : Nat := w.foldl (fun c a => c*16+a) 0

def unpack : Nat → Nat → Word7
  | 0,_ => []
  | n+1,c => unpack n (c/16) ++ [c%16]

def whereAt (w : Word7) : Nat :=
  (ciTab 7 (permCodes 7 7))[(permCodes 7 7).idxOf (pack w)]!

def mask (x : Rows7) := ((x.map Prod.snd).flatten.map whereAt)

def moved (e : Word7) (a : Rows7) : Rows7 :=
  a.map fun x => (x.1,x.2.map (rename e))

def smallMask := mask small
def mediumMask := mask medium
def options := shifts.map fun e => mask (moved e small)

def covers (M : ByteArray) (js : List Nat) : Bool :=
  js.all fun j => decide (j < M.size) && M.get! j != 0

def representative (D : Nat) : Bool :=
  let v := unpack 7 (permCodes 7 7).toArray[D]!
  orbit.all fun e => decide (pack v ≤ pack (rename e v))

def take (M : ByteArray) (i r d D : Nat) : Bool :=
  if i ≠ 0 then true
  else if r = 16 ∧ d = 8 then !covers M smallMask || representative D
  else if r = 21 ∧ d = 14 then !(options.any (covers M))
  else if r = 22 ∧ d = 15 then !covers M mediumMask
  else true

end SuperpermLowerBounds.Seven.SeedMask
