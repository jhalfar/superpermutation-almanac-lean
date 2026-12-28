import DualRide

/- The search enters the second ring and the final open piece with
   fixed remaining targets. The price table below builds on Seven.Hops.
   The original search handles unlisted pairs of targets. -/
namespace SuperpermLowerBounds.SeedJ16.Fare
open FastK16 (baGetU8 u32_sub_one_lt)

def relevant (ctx : SeedJ16Ctx) (i r rem : UInt32) : Bool :=
  if h : rem > 0 then
    let idx := rem - 1
    let gi := (baGetU8 ctx.gatePi idx.toUSize).toUInt32
    let gr := (baGetU8 ctx.gateR idx.toUSize).toUInt32
    (gi == i && gr == r) || relevant ctx i r idx
  else false
termination_by rem.toNat
decreasing_by exact u32_sub_one_lt h

structure Cell where
  topLight : Int64
  topHeavy : Int64
  low : UInt32
  high : UInt32
  only : UInt32
  light : Bool
  heavy : Bool
  finish : Bool
  gate : Bool

def topV (t r d : UInt32) : Int64 :=
  max (vOfFast t r d)
    (max (vOfFast t r (d+1))
      (max (vOfFast t r (d+2))
        (max (vOfFast t r (d+3))
          (max (vOfFast t r (d+4)) (vOfFast t r (d+5))))))

def make (ctx : SeedJ16Ctx) (i t r d : UInt32) (a : Int64) (b : UInt32) : Cell :=
  let c := getKd ctx i
  let y := b - (d + 6 * t)
  let v := vOfFast t r d
  let topLight := topV t (r+1) d
  let topHeavy := topV (t+1) (r+1) d
  { topLight, topHeavy
    low := computeMask ctx i t (r+1) d a b v
    high := computeMask ctx i t (r+1) d a b topLight
    only := computeMask ctx i (t+1) (r+1) d a b topHeavy
    light := k3OkFast ctx i c t r d a b y v
    heavy := k4OkFast ctx i c t a y v
    finish := compOkFast ctx i a y v true
    gate := relevant ctx i r ctx.ng }

structure Table where
  I : UInt32
  V : Int64
  W : UInt32
  cells : Array Cell

def compile (ctx : SeedJ16Ctx) (I : UInt32) (V : Int64) (W : UInt32) : Table :=
  ⟨I, V, W, Array.ofFn (n := (if I == 1 then 1 else 6) * 112 * 75) fun k =>
    make ctx I (UInt32.ofNat (k.val / (112*75))) (UInt32.ofNat ((k.val / 75) % 112))
      (UInt32.ofNat (k.val % 75)) V W⟩

@[inline] def find (ctx : SeedJ16Ctx) (tab : Table) (i t r d : UInt32) (a : Int64) (b : UInt32) : Cell :=
  if i == tab.I && a == tab.V && b == tab.W && r < 112 && d < 75 then
    let k := (t.toNat * 112 + r.toNat) * 75 + d.toNat
    if h : k < tab.cells.size then tab.cells[k] else make ctx i t r d a b
  else make ctx i t r d a b

@[inline] def test (ctx : SeedJ16Ctx) (e : Cell) (i r q d : UInt32) : Bool :=
  if e.gate then checkGate ctx i r q d else true

@[inline] def done (ctx : SeedJ16Ctx) (e : Cell) (i r q d : UInt32) : Bool :=
  e.finish && (i + 1 == ctx.np || checkEarly ctx i r q d)

@[inline] def maskL (ctx : SeedJ16Ctx) (e : Cell) (i t r d : UInt32) (a : Int64) (b : UInt32) (m : Int64) : UInt32 :=
  if vOfFast t r d == m then e.low
  else if e.topLight ≤ m then e.high
  else computeMask ctx i t (r+1) d a b m

@[inline] def maskH (ctx : SeedJ16Ctx) (e : Cell) (i t r d : UInt32) (a : Int64) (b : UInt32) (m : Int64) : UInt32 :=
  if e.topHeavy ≤ m then e.only
  else computeMask ctx i (t+1) (r+1) d a b m

structure Tables where
  ring : Table
  pair8 : Table
  pair18 : Table
  pair16 : Table

def compileAll (ctx : SeedJ16Ctx) : Tables :=
  ⟨compile ctx 1 44 74,compile ctx 2 36 66,compile ctx 2 29 56,compile ctx 2 33 58⟩

@[inline] def choose (tabs : Tables) (i : UInt32) (a : Int64) : Table :=
  if i == 1 then tabs.ring
  else if a == 36 then tabs.pair8
  else if a == 29 then tabs.pair18
  else tabs.pair16

@[inline] def route (ctx : SeedJ16Ctx) (tabs : Tables) (fuel i : UInt32) (a : Int64) (b : UInt32)
    (next : Table → ByteArray → ByteArray) (prev : UInt32) (st am pMM : UInt64) (M : ByteArray) : ByteArray :=
  let t := choose tabs i a
  if i == t.I && a == t.V && b == t.W then next t M else Orbit.go ctx prev fuel st am pMM M

end SuperpermLowerBounds.SeedJ16.Fare
