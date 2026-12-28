import Seven.SeedFuse

/- The [8,15] T2a ring leaves an open piece with one of three common
   targets. This specialization of Fare shares the arithmetic cache with
   the four-row transfer solver and uses the original formula on a miss. -/
namespace SuperpermLowerBounds.SeedJ16.PriceA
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
  ⟨I, V, W, Array.ofFn (n := (if I == 0 then 1 else 8) * 128 * 90) fun k =>
    make ctx I (UInt32.ofNat (k.val / (128*90))) (UInt32.ofNat ((k.val / 90) % 128))
      (UInt32.ofNat (k.val % 90)) V W⟩

@[inline] def find (ctx : SeedJ16Ctx) (tab : Table) (i t r d : UInt32) (a : Int64) (b : UInt32) : Cell :=
  if i == tab.I && a == tab.V && b == tab.W && r < 128 && d < 90 then
    let k := (t.toNat * 128 + r.toNat) * 90 + d.toNat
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
  h8 : Table
  h14 : Table
  h15 : Table

def compileAll (ctx : SeedJ16Ctx) : Tables :=
  ⟨compile ctx 0 46 89,compile ctx 1 38 81,compile ctx 1 39 75,compile ctx 1 39 74⟩

@[inline] def choose (tabs : Tables) (w : UInt32) : Table :=
  if w == 81 then tabs.h8 else if w == 75 then tabs.h14 else tabs.h15

end SuperpermLowerBounds.SeedJ16.PriceA
