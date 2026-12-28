import Seven.PriceAGo

/- Before descending, rule PREV on the next step already requires a large enough
   maximum price. The table stores lower bounds on that maximum for all six
   possible row lengths. No assumption on the actual inputs is needed. -/
namespace SuperpermLowerBounds.SeedJ16.Summit
open FastK16 (baGetU8 baSetU8 baGetU16 packU16Arr packI64Arr u32_sub_one_lt)

def floorV : Int64 := -1099511627776
def ceilV : Int64 := 1099511627776

def barrier (f z cn ar : Int64) : Int64 :=
  if z < 0 && z ≤ f && floorV ≤ z && f ≤ ceilV && z < ar && 0 < cn && cn ≤ ceilV
  then cn else floorV

def price (ctx : SeedJ16Ctx) (kind : UInt32) (f : Int64)
    (tl : UInt32) (need : Int64) (om : UInt32) : Int64 :=
  if kind == 0 then
    barrier f f (ctx.pa * need + Seven.Read.word ctx.cn1BaseBA om.toUSize)
      (ctx.pa * need + Seven.Read.word ctx.a2pBaseBA (tl * ctx.C + om).toUSize)
  else
    let need' := need + 5
    let om' := om - 6
    barrier f (f - ctx.ph) (ctx.pa * need' + Seven.Read.word ctx.cn1BaseBA om'.toUSize - ctx.ph2)
      (ctx.pa * need' + Seven.Read.word ctx.a2pBaseBA ((tl-1)*ctx.C + om').toUSize)

def fee (ctx : SeedJ16Ctx) (i t r d : UInt32) (a : Int64) (b : UInt32) : Int64 :=
  let c := getKd ctx i
  let v := vOfFast t r d
  let y := b - (d + 6 * t)
  if (i == ctx.rp && c != 0) && !compOkFast ctx i a y v true then
    let f := ctx.pa * u32ToI64 r - ctx.pb * u32ToI64 d - ctx.ph2 * u32ToI64 t
    let u := if k3OkFast ctx i c t r d a b y v then price ctx 0 f (c - 1 - t) (a - v) y else ceilV
    let z := if k4OkFast ctx i c t a y v then price ctx 1 f (c - 1 - t) (a - v) y else ceilV
    if u ≤ z then u else z
  else floorV

def required (ctx : SeedJ16Ctx) (st am : UInt64) : Int64 :=
  fee ctx (st &&& 15).toUInt32 ((st >>> 4) &&& 15).toUInt32
    ((st >>> 8) &&& 255).toUInt32 ((st >>> 16) &&& 255).toUInt32
    (fstI64 am) ((st >>> 24) &&& 255).toUInt32

def child (ctx : SeedJ16Ctx) (i t r d : UInt32) (a : Int64) (b n : UInt32) : Int64 :=
  required ctx (packSt i t r (d+n) b 0 0 0) (packI32Pair a 0)
structure Bounds where
  p0 : Int64
  p1 : Int64
  p2 : Int64
  p3 : Int64
  p4 : Int64
  p5 : Int64

def free : Bounds := ⟨floorV,floorV,floorV,floorV,floorV,floorV⟩

def ready (ctx : SeedJ16Ctx) (live : Bool) (i t r d : UInt32) (a : Int64) (b : UInt32) : Bounds :=
  if live && i == ctx.rp then
    let atN := child ctx i t r d a b
    ⟨atN 0,atN 1,atN 2,atN 3,atN 4,atN 5⟩
  else free

@[inline] def boundAt (e : Bounds) (n : UInt32) : Int64 :=
  if n == 0 then e.p0 else if n == 1 then e.p1 else if n == 2 then e.p2 else
  if n == 3 then e.p3 else if n == 4 then e.p4 else if n == 5 then e.p5 else floorV

@[inline] def prune (e : Bounds) (fuel : UInt32) (p : UInt64) (n : UInt32) : Bool :=
  fuel > 0 && sndI64 p < boundAt e n

structure Entry where
  cell : PriceA.Cell
  light : Bounds
  heavy : Bounds

def build (ctx : SeedJ16Ctx) (i t r d : UInt32) (a : Int64) (b : UInt32) : Entry :=
  let e := PriceA.make ctx i t r d a b
  ⟨e,ready ctx e.light i t (r+1) d a b,ready ctx e.heavy i (t+1) (r+1) d a b⟩

structure Table where
  I : UInt32
  V : Int64
  W : UInt32
  cells : Array Entry

def compile (ctx : SeedJ16Ctx) (I : UInt32) (V : Int64) (W : UInt32) : Table :=
  ⟨I, V, W, Array.ofFn (n := (if I == 0 then 1 else 8) * 128 * 90) fun k =>
    build ctx I (UInt32.ofNat (k.val / (128*90))) (UInt32.ofNat ((k.val / 90) % 128))
      (UInt32.ofNat (k.val % 90)) V W⟩

@[inline] def find (ctx : SeedJ16Ctx) (tab : Table) (i t r d : UInt32) (a : Int64) (b : UInt32) : Entry :=
  if i == tab.I && a == tab.V && b == tab.W && r < 128 && d < 90 then
    let k := (t.toNat * 128 + r.toNat) * 90 + d.toNat
    if h : k < tab.cells.size then tab.cells[k] else build ctx i t r d a b
  else build ctx i t r d a b

structure Tables where
  ring : Table
  h8 : Table
  h14 : Table
  h15 : Table

def compileAll (ctx : SeedJ16Ctx) : Tables :=
  ⟨compile ctx 0 46 89,compile ctx 1 38 81,compile ctx 1 39 75,compile ctx 1 39 74⟩

@[inline] def choose (tabs : Tables) (w : UInt32) : Table :=
  if w == 81 then tabs.h8 else if w == 75 then tabs.h14 else tabs.h15

end SuperpermLowerBounds.SeedJ16.Summit
