import Fast7.Peak

/- A contiguous interval of residues in one geometric search.
   All partition-independent setup is shared. -/
namespace SuperpermLowerBounds.Seven.Ports.Bulk
open Diagram Packed Hinge
open Braid (Pack paid starts actions selectPlans)
open Flash (Choices choose lookup assemble)

structure Span where
  lo : Nat
  hi : Nat

@[inline] def Span.test (g : @& Span) (x : Nat) : Bool :=
  decide (g.lo ≤ x) && decide (x < g.hi)

@[specialize] def loop (light : Nat → Nat → Nat → List Group) (heavy : Nat → Nat → Pack)
    (code : @& Array Line) (js : Bool) (fg nt : @& Nat) (g : @& Span) :
    @& Nat → @& Nat → @& Nat → @& Nat → @& Nat → @& Nat → ByteArray → ByteArray
  | 0, _, _, _, _, _, _ => ByteArray.empty
  | fuel + 1, i, q, prev, top, occ, B =>
    let l := code[i]!
    if l.bad then ByteArray.empty
    else if fuel != fg || g.test ((q + 8192 * l.d) % nt) then
      let a := screen prev l.left
      let u := l.right
      let wide := fuel != fg+1
      let B1 := if a.mask != 0 then Hinge.sweep js wide prev 0 a.mask top occ
        (fun h e t z B' => loop light heavy code js fg nt g fuel a.dest[h]! e h t z B')
        (light q prev a.mask) B else B
      if B1.size == 0 then B1
      else if u.mask != 0 then paid js wide prev u.mask top occ
        (fun h e t z B' => loop light heavy code js fg nt g fuel u.dest[h]! e h t z B')
        (heavy q prev) B1 else B1
    else B

@[specialize] def unit (ci nxt : Nat → Nat) (light : Nat → Nat → Nat → List Group)
    (heavy : Nat → Nat → Pack)
    (st : Nat) (code : Array Line) (js : Bool) (sz fuel fg nt : Nat) (g : Span) : Bool :=
  (PS.walk ci nxt (fun h e B => loop light heavy code js fg nt g fuel h e h 2 0 B)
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
  let light := Flash.lookup jl.length (assemble ci nxt s3 (starts key nxt s4 0))
  let heavy := selectPlans jl.length (actions ci nxt key s3 s4)
  unit ci nxt light heavy
    (jl.idxOf (PS.idcF 7)) code js jl.length fuel (fuel-ds) nt ⟨pa,pb⟩

def peak (C : Scale) (caps : List (List Nat)) (s lo hi : Nat) (js : Bool)
    (q cap fuel ds nt pa pb : Nat) : Bool :=
  let U := plan (book C 7 caps s lo hi)
  let G := Peak.precise U (s+1) (hi+1) 6 q cap
  if valid G U 6 then launch (Train.compile G.code) js fuel ds nt pa pb else true

end SuperpermLowerBounds.Seven.Ports.Bulk
