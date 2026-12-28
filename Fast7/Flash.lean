import Fast7.Braid

/- Precompile the ordinary moves. In particular a long target after
   a row of length at least two needs only the primary pair. -/
namespace SuperpermLowerBounds.Seven.Ports.Flash
open Diagram Packed Hinge
open Braid (Pack paid starts actions selectPlans)

def keep (last before : Nat) (a : Arc) : Bool :=
  !a.shift && !a.back && last != a.row.keys.c0 &&
    !(before == a.row.keys.c3 && last == a.row.keys.c4)

structure Choices where
  full : List Group
  primary : List Group
  multiple : List Group
  loose : List Group

def assemble (ci nxt : Nat → Nat) (s3 s4 : Nat → List Nat) (q : Nat) : Choices :=
  let p := fullEnds ci nxt s3 s4
  let xs := moves ci nxt s3 q
  let test := keep (ci q) (shape ci nxt q).c5
  let core := groups p (xs.filter test)
  let rest := xs.filter (fun a => ci q != a.row.keys.c0 && !test a)
  ⟨plain ci nxt (p q).1,core,
    core ++ (rest.filter (fun a => !a.shift)).map Group.one,
    core ++ rest.map Group.one⟩

@[inline] def choose (a : @& Choices) (prev m : @& Nat) : List Group :=
  if prev == 0 then a.full
  else if m == 32 || (prev ≤ 4 && (m &&& 23) == 0) then a.primary
  else if m % 2 == 0 then a.multiple else a.loose

@[noinline] def fill (n : Nat) (f : Nat → Choices) : Array Choices :=
  Array.ofFn (n:=n) fun i => f i.val

@[inline] def lookup (n : Nat) (f : Nat → Choices) : Nat → Nat → Nat → List Group :=
  let t := fill n f
  fun q p m => if h : q < t.size then choose t[q] p m else choose (f q) p m

@[specialize] def loop (light : Nat → Nat → Nat → List Group) (heavy : Nat → Nat → Pack)
    (code : @& Array Line) (js : Bool) (fg nt tp : @& Nat) :
    @& Nat → @& Nat → @& Nat → @& Nat → @& Nat → @& Nat → ByteArray → ByteArray
  | 0, _, _, _, _, _, _ => ByteArray.empty
  | fuel + 1, i, q, prev, top, occ, B =>
    let l := code[i]!
    if l.bad then ByteArray.empty
    else if fuel != fg || (q + 8192 * l.d) % nt == tp then
      let a := screen prev l.left
      let u := l.right
      let wide := fuel != fg+1
      let B1 := if a.mask != 0 then Hinge.sweep js wide prev 0 a.mask top occ
        (fun h e t z B' => loop light heavy code js fg nt tp fuel a.dest[h]! e h t z B')
        (light q prev a.mask) B else B
      if B1.size == 0 then B1
      else if u.mask != 0 then paid js wide prev u.mask top occ
        (fun h e t z B' => loop light heavy code js fg nt tp fuel u.dest[h]! e h t z B')
        (heavy q prev) B1 else B1
    else B

@[specialize] def unit (ci nxt : Nat → Nat) (light : Nat → Nat → Nat → List Group)
    (heavy : Nat → Nat → Pack)
    (st : Nat) (code : Array Line) (js : Bool) (sz fuel fg nt tp : Nat) : Bool :=
  (PS.walk ci nxt (fun h e B => loop light heavy code js fg nt tp fuel h e h 2 0 B)
    6 st (PS.marks0 sz)).size == 0

@[noinline] def launch (code : Array Line) (js : Bool) (fuel ds nt pa pb : Nat) : Bool :=
  let jl := PS.permCodes 7 7
  let keys := jl.toArray
  let ciT := PS.ciTab 7 jl
  let nxtT := PS.nxtTab 7 jl
  let s3T := PS.sdTab 7 3 jl
  let s4T := PS.sdTab 7 4 jl
  let ci := fun i : Nat => ciT[i]!
  let nxt := fun i : Nat => nxtT[i]!
  let key := fun i : Nat => keys[i]!
  let s3 := fun i : Nat => s3T[i]!
  let s4 := fun i : Nat => s4T[i]!
  let light := lookup jl.length (assemble ci nxt s3 (starts key nxt s4 0))
  let heavy := selectPlans jl.length (actions ci nxt key s3 s4)
  KS.par (fun tp => unit ci nxt light heavy
    (jl.idxOf (PS.idcF 7)) code js jl.length fuel (fuel-ds) nt tp) pa pb

end SuperpermLowerBounds.Seven.Ports.Flash
