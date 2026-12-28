import Fast7.Bulk
import Fast7.Bytes

/- The row search of Fast7.Bulk over byte tables and machine words.
   The move lists, the rows and the diagram are written once into byte tables.
   Before the search every table entry is read back and compared with the
   record it stands for; if a comparison fails, the search of Fast7.Bulk runs. -/
namespace SuperpermLowerBounds.Seven.Ports.Swift
open Diagram Packed Hinge
open Braid (Pack Plans starts actions mode)
open Flash (Choices assemble)
open Bulk (Span)
open Bytes

/-! ### Rows

A row occupies 24 bytes from its base `r`: six mark positions, then six end entries,
two bytes each. -/

abbrev Call := UInt32 → UInt32 → UInt8 → UInt64 → ByteArray → ByteArray

@[inline] def busy (occ : UInt64) (v : UInt8) : Bool :=
  v != 0 && (v == 1 || (occ >>> v.toUInt64) &&& 1 != 0)

@[inline] def activate (occ : UInt64) (v : UInt8) : UInt64 :=
  if v == 0 then occ else occ ||| (1 <<< (v ^^^ 1).toUInt64)

@[inline] def point (rows : @& ByteArray) (fn : Call) (top : UInt8)
    (tail : UInt32 → UInt64 → ByteArray → ByteArray) (h k m : UInt32) (occ : UInt64)
    (B : ByteArray) : ByteArray :=
  if m == 0 then B
  else
    let c := rd16 rows k
    let tag := mget B c
    if busy occ tag then B
    else
      let state := activate occ tag
      let B1 := if m % 2 == 1 then fn h (rd16 rows (k+12)) top state (mset B c 1) else mset B c 1
      if B1.size == 0 then B1
      else mset (tail (m/2) state B1) c tag

@[inline] def lightScan (rows : @& ByteArray) (r : UInt32) (B : @& ByteArray) (m : UInt32) : Bool :=
  if m == 0 then false else if mget B (rd16 rows r) == 1 then false else
  if m % 2 == 1 then true else let m := m / 2
  if m == 0 then false else if mget B (rd16 rows (r+2)) == 1 then false else
  if m % 2 == 1 then true else let m := m / 2
  if m == 0 then false else if mget B (rd16 rows (r+4)) == 1 then false else
  if m % 2 == 1 then true else let m := m / 2
  if m == 0 then false else if mget B (rd16 rows (r+6)) == 1 then false else
  if m % 2 == 1 then true else let m := m / 2
  if m == 0 then false else if mget B (rd16 rows (r+8)) == 1 then false else
  if m % 2 == 1 then true else let m := m / 2
  if m == 0 then false else if mget B (rd16 rows (r+10)) == 1 then false else m % 2 == 1

@[inline] def strip (rows : @& ByteArray) (r : UInt32) (fn : Call) (top : UInt8) (occ : UInt64)
    (m : UInt32) (B : ByteArray) : ByteArray :=
  if lightScan rows r B m then
    let t0 := point rows fn top (fun _ _ b => b) 0 (r+10)
    let t1 := point rows fn top t0 1 (r+8)
    let t2 := point rows fn top t1 2 (r+6)
    let t3 := point rows fn top t2 3 (r+4)
    let t4 := point rows fn top t3 4 (r+2)
    let t5 := point rows fn top t4 5 r
    t5 m occ B
  else B

@[inline] def paint (rows : @& ByteArray) (r : UInt32) (u v : UInt8) (B : ByteArray) : ByteArray :=
  mset (mset (mset (mset (mset (mset B (rd16 rows r) u) (rd16 rows (r+2)) v) (rd16 rows (r+4)) v)
    (rd16 rows (r+6)) v) (rd16 rows (r+8)) v) (rd16 rows (r+10)) u

@[inline] def full (rows : @& ByteArray) (r : UInt32) (B : @& ByteArray) : Bool :=
  if mget B (rd16 rows r) != 0 then false
  else if mget B (rd16 rows (r+2)) != 0 then false
  else if mget B (rd16 rows (r+4)) != 0 then false
  else if mget B (rd16 rows (r+6)) != 0 then false
  else if mget B (rd16 rows (r+8)) != 0 then false
  else if mget B (rd16 rows (r+10)) != 0 then false
  else true

@[inline] def coupled (rows : @& ByteArray) (x y : UInt32) (fn : Call) (top : UInt8) (occ : UInt64)
    (B : ByteArray) : ByteArray :=
  let a := paint rows x 1 top B
  let b := paint rows y 1 (top+1) a
  let z := fn 0 (rd16 rows (x+10+12)) (top+2) occ b
  if z.size == 0 then z else paint rows x 0 0 (paint rows y 0 0 z)

@[inline] def visitPair (rows : @& ByteArray) (wide : Bool) (x y : UInt32) (fn : Call) (top : UInt8)
    (occ : UInt64) (m n : UInt32) (B : ByteArray) : ByteArray :=
  if wide && top < 62 && m / 32 % 2 == 1 && n / 32 % 2 == 1 && full rows x B && full rows y B then
    let Z := coupled rows x y fn top occ B
    if Z.size == 0 then Z
    else
      let A := strip rows x fn top occ (m%32) Z
      if A.size == 0 then A else strip rows y fn top occ (n%32) A
  else
    let A := strip rows x fn top occ m B
    if A.size == 0 then A else strip rows y fn top occ n A

/-! ### Moves

A move is two bytes: the row number in the low 13 bits, then the two flags of `Arc`.
A list entry is two moves; the second is 65535 for a single move. -/

@[inline] def maskOf (c : UInt32) (js : Bool) (prev e m : UInt32) : UInt32 :=
  let b := if js && c / 8192 % 2 == 1 then m % 2 else m
  if e == 0 && prev ≤ 4 && c / 16384 % 2 == 1 then
    if prev == 0 then 0 else b &&& 55
  else b

@[inline] def lightSlot (prev m : UInt32) : UInt32 :=
  if prev == 0 then 0
  else if m == 32 || (prev ≤ 4 && (m &&& 23) == 0) then 1
  else if m % 2 == 0 then 2 else 3

@[inline] def heavySlot (prev : UInt32) : UInt32 :=
  if prev == 0 || prev == 2 then 4 else if prev ≤ 4 then 6 else 8

/-! ### The search

A line of the diagram occupies 56 bytes: the flag, the two masks, one unused byte,
the value `d` (4 bytes), six left and six right successors (4 bytes each). -/

mutual
def sweep (rows off mv auto : @& ByteArray) (nl : UInt32) (js : Bool) (fg nt : @& Nat) (g : @& Span)
    (fuel : @& Nat) (db : UInt32) (wide : Bool) (prev e m : UInt32) (top : UInt8) (occ : UInt64)
    (n : Nat) (p : UInt32) (B : ByteArray) : ByteArray :=
  if hn : n = 0 then B else
    let x := rd16 mv p
    let y := rd16 mv (p+2)
    let fn : Call := fun h d t z B' =>
      loop rows off mv auto nl js fg nt g fuel (rd32 auto (db + 4*h)) d h t z B'
    let Z := if y == 65535 then strip rows (x % 8192 * 24) fn top occ (maskOf x js prev e m) B
      else visitPair rows wide (x % 8192 * 24) (y % 8192 * 24) fn top occ
        (maskOf x js prev e m) (maskOf y js prev e m) B
    if Z.size == 0 then Z
    else sweep rows off mv auto nl js fg nt g fuel db wide prev e m top occ (n-1) (p+4) Z
termination_by (2*fuel+1, n)
decreasing_by all_goals (simp_wf; omega)

def loop (rows off mv auto : @& ByteArray) (nl : UInt32) (js : Bool) (fg nt : @& Nat) (g : @& Span)
    (fuel0 : @& Nat) (i q prev : UInt32) (top : UInt8) (occ : UInt64) (B : ByteArray) :
    ByteArray :=
  if h0 : fuel0 = 0 then ByteArray.empty else
    let fuel := fuel0 - 1
    if i < nl then
      let b := i*56
      if rd8 auto b != 0 then ByteArray.empty
      else if fuel != fg || g.test ((q.toNat + 8192 * (rd32 auto (b+4)).toNat) % nt) then
        let am : UInt32 := if prev == 1 then 0 else rd8 auto (b+1) &&& 47
        let um : UInt32 := rd8 auto (b+2)
        let wide := fuel != fg+1
        let B1 := if am != 0 then
            let o := (q*10 + lightSlot prev am)*4
            let s := rd32 off o
            sweep rows off mv auto nl js fg nt g fuel (b+8) wide prev 0 am top occ
              ((rd32 off (o+4) - s) / 4).toNat s B
          else B
        if B1.size == 0 then B1
        else if um != 0 then
          let o := (q*10 + heavySlot prev)*4
          let s := rd32 off o
          let X := sweep rows off mv auto nl js fg nt g fuel (b+32) wide prev 1 um top occ
            ((rd32 off (o+4) - s) / 4).toNat s B1
          if X.size == 0 then X else
            let little := um &&& 23
            if little != 0 then
              let o2 := (q*10 + (heavySlot prev + 1))*4
              let s2 := rd32 off o2
              sweep rows off mv auto nl js fg nt g fuel (b+32) wide prev 1 little top occ
                ((rd32 off (o2+4) - s2) / 4).toNat s2 X
            else X
        else B1
      else B
    else B
termination_by (2*fuel0, 0)
decreasing_by all_goals (simp_wf; omega)
end

/-! ### Writing the tables

Nothing is proved about this part: the comparisons of the next part decide
whether the tables are used. -/

def push16 (B : ByteArray) (v : Nat) : ByteArray :=
  (B.push (v % 256).toUInt8).push (v / 256 % 256).toUInt8

def push32 (B : ByteArray) (v : Nat) : ByteArray := push16 (push16 B (v % 65536)) (v / 65536)

def arcCode (a : Arc) : Nat :=
  a.row.ends.c0 + (if a.shift then 8192 else 0) + (if a.back then 16384 else 0)

def pushGroups : List Group → ByteArray → ByteArray
  | [], B => B
  | .one x :: gs, B => pushGroups gs (push16 (push16 B (arcCode x)) 65535)
  | .two x y :: gs, B => pushGroups gs (push16 (push16 B (arcCode x)) (arcCode y))

/-- The ten lists of one row end, in the order of `lightSlot` and `heavySlot`. -/
def lists (c : Choices) (p : Plans) : List (List Group) :=
  [c.full, c.primary, c.multiple, c.loose, p.long.any, p.long.short,
   p.split.any, p.split.short, p.raw.any, p.raw.short]

/-- Offsets (4 bytes each, one more than there are lists) and entries of all lists. -/
@[noinline] def moveTables (LT : @& Array Choices) (HT : @& Array Plans) :
    ByteArray × ByteArray := Id.run do
  let n := LT.size
  let mut off := ByteArray.emptyWithCapacity (n*40+4)
  let mut mv := ByteArray.emptyWithCapacity (n*400)
  for q in [:n] do
    if h1 : q < LT.size then
      if h2 : q < HT.size then
        for l in lists LT[q] HT[q] do
          off := push32 off mv.size
          mv := pushGroups l mv
  off := push32 off mv.size
  return (off, mv)

@[noinline] def rowTable (n : Nat) (ci nxt : Nat → Nat) : ByteArray := Id.run do
  let mut T := ByteArray.emptyWithCapacity (n*24)
  for d in [:n] do
    let r := row ci nxt d
    for v in [r.keys.c0, r.keys.c1, r.keys.c2, r.keys.c3, r.keys.c4, r.keys.c5,
              r.ends.c0, r.ends.c1, r.ends.c2, r.ends.c3, r.ends.c4, r.ends.c5] do
      T := push16 T v
  return T

def pushAction (a : Action) (B : ByteArray) : ByteArray := Id.run do
  let mut T := B
  for h in [:6] do
    T := push32 T (a.dest.getD h 0)
  return T

@[noinline] def encode (code : Array Line) : ByteArray := Id.run do
  let mut T := ByteArray.emptyWithCapacity (code.size*56)
  for l in code do
    T := T.push (if l.bad then 1 else 0)
    T := T.push l.left.mask.toUInt8
    T := T.push l.right.mask.toUInt8
    T := T.push 0
    T := push32 T l.d
    T := pushAction l.left T
    T := pushAction l.right T
  return T

/-! ### Comparing the tables with the records -/

def rowAt (rows : @& ByteArray) (n : Nat) (r : UInt32) (x : @& Row) : Bool :=
  (rd16 rows r).toNat == x.keys.c0 && (rd16 rows (r+2)).toNat == x.keys.c1 &&
  (rd16 rows (r+4)).toNat == x.keys.c2 && (rd16 rows (r+6)).toNat == x.keys.c3 &&
  (rd16 rows (r+8)).toNat == x.keys.c4 && (rd16 rows (r+10)).toNat == x.keys.c5 &&
  (rd16 rows (r+12)).toNat == x.ends.c0 && (rd16 rows (r+2+12)).toNat == x.ends.c1 &&
  (rd16 rows (r+4+12)).toNat == x.ends.c2 && (rd16 rows (r+6+12)).toNat == x.ends.c3 &&
  (rd16 rows (r+8+12)).toNat == x.ends.c4 && (rd16 rows (r+10+12)).toNat == x.ends.c5 &&
  decide (x.ends.c0 < n) && decide (x.ends.c1 < n) && decide (x.ends.c2 < n) &&
  decide (x.ends.c3 < n) && decide (x.ends.c4 < n) && decide (x.ends.c5 < n)

def arcAt (rows : @& ByteArray) (n : Nat) (c : UInt32) (a : @& Arc) : Bool :=
  rowAt rows n (c % 8192 * 24) a.row && a.shift == (c / 8192 % 2 == 1) &&
    a.back == (c / 16384 % 2 == 1)

def groupsAt (rows mv : @& ByteArray) (n : Nat) : List Group → UInt32 → Bool
  | [], _ => true
  | .one x :: gs, p => rd16 mv (p+2) == 65535 && arcAt rows n (rd16 mv p) x &&
      groupsAt rows mv n gs (p+4)
  | .two x y :: gs, p => rd16 mv (p+2) != 65535 && arcAt rows n (rd16 mv p) x &&
      arcAt rows n (rd16 mv (p+2)) y && groupsAt rows mv n gs (p+4)

def slotAt (rows off mv : @& ByteArray) (n : Nat) (o : UInt32) (L : List Group) : Bool :=
  ((rd32 off (o+4) - rd32 off o) / 4).toNat == L.length && groupsAt rows mv n L (rd32 off o)

@[noinline] def movesAt (rows off mv : @& ByteArray) (n : Nat) (LT : @& Array Choices)
    (HT : @& Array Plans) : Bool :=
  (List.range n).all fun k =>
    let q := k.toUInt32
    if h1 : k < LT.size then
      if h2 : k < HT.size then
        let c := LT[k]
        let p := HT[k]
        slotAt rows off mv n ((q*10+0)*4) c.full &&
        slotAt rows off mv n ((q*10+1)*4) c.primary &&
        slotAt rows off mv n ((q*10+2)*4) c.multiple &&
        slotAt rows off mv n ((q*10+3)*4) c.loose &&
        slotAt rows off mv n ((q*10+4)*4) p.long.any &&
        slotAt rows off mv n ((q*10+(4+1))*4) p.long.short &&
        slotAt rows off mv n ((q*10+6)*4) p.split.any &&
        slotAt rows off mv n ((q*10+(6+1))*4) p.split.short &&
        slotAt rows off mv n ((q*10+8)*4) p.raw.any &&
        slotAt rows off mv n ((q*10+(8+1))*4) p.raw.short
      else false
    else false

def destAt (auto : @& ByteArray) (db : UInt32) (dest : @& Array Nat) : Bool :=
  (rd32 auto (db + 4*0)).toNat == dest.getD 0 0 && (rd32 auto (db + 4*1)).toNat == dest.getD 1 0 &&
  (rd32 auto (db + 4*2)).toNat == dest.getD 2 0 && (rd32 auto (db + 4*3)).toNat == dest.getD 3 0 &&
  (rd32 auto (db + 4*4)).toNat == dest.getD 4 0 && (rd32 auto (db + 4*5)).toNat == dest.getD 5 0

def lineAt (auto : @& ByteArray) (i : UInt32) (l : @& Line) : Bool :=
  (rd8 auto (i*56) != 0) == l.bad && (rd8 auto (i*56+1)).toNat == l.left.mask &&
  (rd8 auto (i*56+2)).toNat == l.right.mask && (rd32 auto (i*56+4)).toNat == l.d &&
  destAt auto (i*56+8) l.left.dest && destAt auto (i*56+32) l.right.dest

@[noinline] def linesAt (auto : @& ByteArray) (code : @& Array Line) : Bool :=
  (List.range code.size).all fun k => lineAt auto k.toUInt32 code[k]!

/-- The first entries of the mark table are tags below 64. -/
def smallTo (B : @& ByteArray) : Nat → Bool
  | 0 => true
  | i+1 => B.get! i < 64 && smallTo B i

/-- The mark table has the expected size and holds tags below 64. -/
def marksOk (B : @& ByteArray) (sz : Nat) : Bool :=
  B.size == sz && smallTo B sz

/-! ### Entry -/

/-- One start of the search. Starts outside the tables go to the search of Fast7.Bulk. -/
@[inline] def enter (rows off mv auto : @& ByteArray) (nl : UInt32)
    (light : Nat → Nat → Nat → List Group) (heavy : Nat → Nat → Pack) (code : @& Array Line)
    (js : Bool) (fg nt : @& Nat) (g : @& Span) (fuel n : @& Nat) (h e : Nat) (B : ByteArray) :
    ByteArray :=
  if h < 4294967296 && e < n && marksOk B n then
    loop rows off mv auto nl js fg nt g fuel h.toUInt32 e.toUInt32 h.toUInt32 2 0 B
  else Bulk.loop light heavy code js fg nt g fuel h e h 2 0 B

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
  let lightF := assemble ci nxt s3 (starts key nxt s4 0)
  let heavyF := actions ci nxt key s3 s4
  let n := jl.length
  let LT := Flash.fill n lightF
  let HT := Braid.fillPlans n heavyF
  let rows := rowTable n ci nxt
  let tabs := moveTables LT HT
  let auto := encode code
  if n < 4294967296 && code.size < 4294967296 && movesAt rows tabs.1 tabs.2 n LT HT &&
      linesAt auto code then
    (PS.walk ci nxt
      (fun h e B => enter rows tabs.1 tabs.2 auto code.size.toUInt32
        (fun q p m => if h : q < LT.size then Flash.choose LT[q] p m else Flash.choose (lightF q) p m)
        (fun q p => if h : q < HT.size then
            if p == 0 || p == 2 then HT[q].long else if p ≤ 4 then HT[q].split else HT[q].raw
          else heavyF q (mode p))
        code js (fuel-ds) nt ⟨pa,pb⟩ fuel n h e B)
      6 (jl.idxOf (PS.idcF 7)) (PS.marks0 n)).size == 0
  else Bulk.launch code js fuel ds nt pa pb

/-- `Bulk.peak` with the table search. -/
def peak (C : Scale) (caps : List (List Nat)) (s lo hi : Nat) (js : Bool)
    (q cap fuel ds nt pa pb : Nat) : Bool :=
  let U := plan (book C 7 caps s lo hi)
  let G := Peak.precise U (s+1) (hi+1) 6 q cap
  if valid G U 6 then launch (Train.compile G.code) js fuel ds nt pa pb else true

end SuperpermLowerBounds.Seven.Ports.Swift
