import Fast7.Flash

/- At each (t,r,d), take the largest input margin ever tested on
   any arithmetic continuation, pulled back by Seven.need.
   Entries at or above this value can use a common high margin.
   As in Seven.Diagram, validation is independent of the builder. -/
namespace SuperpermLowerBounds.Seven.Ports.Peak
open Diagram

@[inline] def addr (A W t r d : Nat) := ((150-r)*A+t)*W+d

def highest (U : Model) (A W t r d n : Nat) (tops : @& Array Int) : Int := Id.run do
  let a := min 0 (U.threshold t r d)
  let mut z := -1000000
  for e in [:2] do
    if n == 4 || n == 2+e then
      let v := pick U.light U.heavy e t r d
      let mut b := a
      if t+e < A && r < 150 then
        for h in [:min 6 (W-d)] do
          b := max b tops[addr A W (t+e) (r+1) (d+h)]!
      z := max z (need v b)
  return z

@[noinline] def peaks (U : Model) (A W : Nat) : Array Int := Id.run do
  let mut tops : Array Int := Array.emptyWithCapacity (150*A*W)
  for i in [:150] do
    let r := 150-i
    for t in [:A] do
      for d in [:W] do
        let n := U.raw t r d
        let z := if n ≤ 1 then (-1000000 : Int) else highest U A W t r d n tops
        tops := tops.push z
  return tops

def roundUp (A W q : Nat) (tops : @& Array Int) (p : Label) : Label :=
  if tops[addr A W p.t p.r p.d]! ≤ p.z then {p with z := max 1000000 p.z} else
  if q ≤ 1 then p else { p with z := -((-p.z:Int)/q)*q }

def advanceQueue (U : Model) (A W kb q : Nat) (tops : @& Array Int) (p : Label) (e : Nat) (b : Queue) : Action × Queue := Id.run do
  if !U.can p e then return (⟨0,#[]⟩,b)
  let mut mk := 0
  let mut dst := #[]
  let mut queue := b
  for h in [:kb] do
    let y := U.child p e h
    if U.live y then
      let (i,a) := queue.intern (roundUp A W q tops y)
      mk := mk + 2^(kb-1-h)
      dst := dst.push i
      queue := a
    else
      dst := dst.push 0
  return (⟨mk,dst⟩,queue)

def precise (U : Model) (A W kb q cap : Nat) : Machine := Id.run do
  let tops := peaks U A W
  let mut b : Queue := {}
  for h in [:kb] do
    b := (b.intern (initial h)).2
  for i in [:cap] do
    if i ≥ b.tags.size then break
    let p := b.tags[i]!
    if p.r ≥ 150 || U.num p == 1 then
      b := {b with data := b.data.push ⟨true,p.d,default,default⟩}
    else
      let (a,b₁) := advanceQueue U A W kb q tops p 0 b
      let (a',b₂) := advanceQueue U A W kb q tops p 1 b₁
      b := {b₂ with data := b₂.data.push ⟨false,p.d,a,a'⟩}
  return ⟨b.tags,b.data⟩

end SuperpermLowerBounds.Seven.Ports.Peak
