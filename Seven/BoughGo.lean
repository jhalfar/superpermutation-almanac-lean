import Seven.CanopyGo

-- Search loop adapted from LowerBounds/FastJ16Search.lean by Stefan Djokovic,
-- superpermutation-almanac-lean, commit d8beb42a47aed0ad5d844fea90c327b85500cafa.
/- Store six block addresses once per starting word. An active length still
   uses the same class checks and byte restoration as walkJFast. -/
namespace SuperpermLowerBounds.SeedJ16.Bough
open Summit (Tables Table find choose compileAll)
open Canopy (mask)
open KS (par)
open J15 (digs)
open J16 (Rules)
open FastK16 (baGetU8 baSetU8 baGetU16 baGetI64 packU16Arr packI64Arr u32_sub_one_lt)

structure Row where
  d1 : UInt32
  d2 : UInt32
  d3 : UInt32
  d4 : UInt32
  d5 : UInt32
  c0 : UInt32
  c1 : UInt32
  c2 : UInt32
  c3 : UInt32
  c4 : UInt32
  c5 : UInt32

def record (ctx : SeedJ16Ctx) (d0 : UInt32) : Row :=
  let d1 := baGetU16 ctx.nxtBA d0.toUSize
  let d2 := baGetU16 ctx.nxtBA d1.toUSize
  let d3 := baGetU16 ctx.nxtBA d2.toUSize
  let d4 := baGetU16 ctx.nxtBA d3.toUSize
  let d5 := baGetU16 ctx.nxtBA d4.toUSize
  ⟨d1,d2,d3,d4,d5,
    baGetU16 ctx.ciBA d0.toUSize,
    baGetU16 ctx.ciBA d1.toUSize,
    baGetU16 ctx.ciBA d2.toUSize,
    baGetU16 ctx.ciBA d3.toUSize,
    baGetU16 ctx.ciBA d4.toUSize,
    baGetU16 ctx.ciBA d5.toUSize⟩

def book (ctx : SeedJ16Ctx) : Array Row :=
  Array.ofFn (n:=5040) fun i => record ctx (UInt32.ofNat i.val)

@[inline] def fetch (ctx : SeedJ16Ctx) (B : Array Row) (d : UInt32) : Row :=
  if h : d.toNat < B.size then B[d.toNat] else record ctx d

@[inline] def trim (ctx : SeedJ16Ctx) (prev i q : UInt32) (row : Row) (mk : UInt32) : UInt32 :=
  if getKd ctx i == 0 then mk
  else if prev == 1 then 0
  else if prev ≤ 4 && baGetU16 ctx.ciBA q.toUSize == row.c5 then
    if prev == 0 then 0 else mk &&& 55
  else mk

@[inline] def leg (ctx : SeedJ16Ctx) (visit : UInt32 → UInt32 → UInt32 → ByteArray → ByteArray)
    (pm : UInt8) (n D key : UInt32) (tail : UInt32 → UInt32 → ByteArray → ByteArray)
    (mk du : UInt32) (M : ByteArray) : ByteArray :=
  if mk == 0 then M
  else
    let c := key.toUSize
    let o := baGetU8 M c
    if o == pm then M
    else if o != 0 && ctx.bm <= du then M
    else
      let du' := if o != 0 then du + 1 else du
      let M0 := baSetU8 M c pm
      let M1 := if (mk &&& 1) != 0 then visit n D du' M0 else M0
      if M1.usize == 0 then M1
      else
        let mk' := mk >>> 1
        let M2 := if mk' != 0 then tail mk' du' M1 else M1
        if M2.usize == 0 then M2
        else baSetU8 M2 c o

@[inline] def sweep (ctx : SeedJ16Ctx) (visit : UInt32 → UInt32 → UInt32 → ByteArray → ByteArray)
    (pm : UInt8) (row : Row) (mk du d0 : UInt32) (M : ByteArray) : ByteArray :=
  let t0 := leg ctx visit pm 0 row.d5 row.c5 (fun _ _ W => W)
  let t1 := leg ctx visit pm 1 row.d4 row.c4 t0
  let t2 := leg ctx visit pm 2 row.d3 row.c3 t1
  let t3 := leg ctx visit pm 3 row.d2 row.c2 t2
  let t4 := leg ctx visit pm 4 row.d1 row.c1 t3
  let t5 := leg ctx visit pm 5 d0 row.c0 t4
  t5 mk du M

def go (ctx : SeedJ16Ctx) (B : Array Row) (tabs : Tables) (table : Table) (a0 a1 a2 a3 prev fuel : UInt32) (st am pMM : UInt64) (M : ByteArray) : ByteArray :=
  if _hf : fuel > 0 then
    let i : UInt32 := (st &&& 15).toUInt32
    let t : UInt32 := ((st >>> 4) &&& 15).toUInt32
    let r : UInt32 := ((st >>> 8) &&& 255).toUInt32
    let d : UInt32 := ((st >>> 16) &&& 255).toUInt32
    let b : UInt32 := ((st >>> 24) &&& 255).toUInt32
    let du : UInt32 := ((st >>> 32) &&& 15).toUInt32
    let z : UInt32 := ((st >>> 36) &&& 8191).toUInt32
    let q : UInt32 := ((st >>> 49) &&& 8191).toUInt32
    let info := find ctx table i t r d (fstI64 am) b
    let entry := info.cell
    if PriceA.test ctx entry i r q d then
      let fuel' := fuel - 1
      let a := fstI64 am
      let m := sndI64 am
      let pm := fstI64 pMM
      let pM := sndI64 pMM
      let c := getKd ctx i
      let wt := d + 6 * t
      let y := b - wt
      let v := vOfFast t r d
      let M1 :=
        if PriceA.done ctx entry i r q d &&
            (if c == 0 then 2 <= r && getLo ctx i <= d && d <= getHi ctx i && s3Contains ctx q z
             else m < v) &&
            xcFast ctx i c t r d a b pm pM then
          if i + 1 == ctx.np then ByteArray.empty
          else
            let ni := i + 1
            let na := a - v
            let mk := computeMask ctx ni 0 1 0 na y (-6)
            if mk == 0 then M
            else
              let pmMark := UInt8.ofNat (ni.toNat + 1)
              let nam := packI32Pair na (-6)
              loopU32 5040 0 (fun D M' =>
                if Seven.SeedMask.take M' i.toNat r.toNat d.toNat D.toNat then (walkJFast ctx (fun n e du' M'' =>
                  go ctx B tabs (choose tabs y) a1 a2 a3 q n fuel' (packSt ni 0 1 n y du' D e) nam 0 M'')
                  pmMark 6 mk du D M') else M') M
        else M
      if M1.usize == 0 then M1
      else
        let m' := if m > v then m else v
        let nam' := packI32Pair a m'
        let pmMark := UInt8.ofNat (i.toNat + 1)
        let cut := if c != 0 && 5 <= r then baGetU16 ctx.nxtBA a0.toUSize else 9999
        let cq := if ctx.js then baGetU16 ctx.b2CiBA q.toUSize else 9999
        let fBase := ctx.pa * u32ToI64 r - ctx.pb * u32ToI64 d - ctx.ph2 * u32ToI64 t
        let M2 :=
          if entry.light && xrFast ctx 0 i c t r d a b pm pM then
            let nr := r + 1
            let mk := Seven.Thin.filter 1 (PriceA.maskL ctx entry i t r d a b m')
            if mk == 0 then M1
            else
              let npm := if pm < fBase then pm else fBase
              let npM := if pM > fBase then pM else fBase
              let npMM := packI32Pair npm npM
              let live := mask info.light fuel' npMM
              let s3Base := q.toUSize * 6
              loopU32 6 0 (fun idx M' =>
                let D := baGetU16 ctx.s3BA (s3Base + idx.toUSize)
                let row := fetch ctx B D
                let emk := trim ctx prev i q row (if ctx.js && row.c0 == cq then mk &&& 1 else mk)
                if D == cut || emk == 0 then M'
                else sweep ctx (fun n e du' M'' =>
                  go ctx B tabs table a1 a2 a3 q n fuel' (packSt i t nr (d + n) b du' z e) nam' npMM M'')
                  pmMark row (emk &&& live) du D M') M1
          else M1
        if M2.usize == 0 then M2
        else if entry.heavy && xrFast ctx 1 i c t r d a b pm pM then
          let nt1 := t + 1
          let nr := r + 1
          let mk := PriceA.maskH ctx entry i t r d a b m'
          if mk == 0 then M2
          else
            let fp := fBase - ctx.ph
            let npm := if pm < fp then pm else fp
            let npM := if pM > fp then pM else fp
            let npMM := packI32Pair npm npM
            let live := mask info.heavy fuel' npMM
            let s4Base := q.toUSize * 24
            loopU32 24 0 (fun idx M' =>
              let D := baGetU16 ctx.s4BA (s4Base + idx.toUSize)
              let row := fetch ctx B D
              let emk := if ctx.js && row.c0 == cq then mk &&& 1 else mk
              if D == cut || emk == 0 then M'
              else sweep ctx (fun n e du' M'' =>
                go ctx B tabs table a1 a2 a3 q n fuel' (packSt i nt1 nr (d + n) b du' z e) nam' npMM M'')
                pmMark row (emk &&& live) du D M') M2
        else M2
    else M
  else ByteArray.empty
termination_by fuel.toNat
decreasing_by all_goals exact u32_sub_one_lt _hf

def runJointPart (bj : BuiltJoint) (tp : Nat) : Bool :=
  let ds := digs bj.gs tp
  let ng := ds.length
  let piArr := Array.ofFn (n := ng) fun i => UInt8.ofNat (ds[i.val]!.1)
  let rArr  := Array.ofFn (n := ng) fun i => UInt8.ofNat (ds[i.val]!.2.1)
  let mArr  := Array.ofFn (n := ng) fun i => UInt32.ofNat (ds[i.val]!.2.2.1)
  let dArr  := Array.ofFn (n := ng) fun i => UInt32.ofNat (ds[i.val]!.2.2.2)
  let ctx := { bj.ctx0 with
    gatePi := ByteArray.mk piArr, gateR := ByteArray.mk rArr,
    gateMod := packU16Arr mArr, gateDig := packU16Arr dArr,
    ng := UInt32.ofNat ng }
  let mk := computeMask ctx 0 0 1 0 bj.V bj.W (-6)
  if mk == 0 then false
  else
    let B := book ctx
    let tabs := compileAll ctx
    let M0 := ByteArray.mk (Array.replicate bj.sz 0)
    let am0 := packI32Pair bj.V (-6)
    (walkJFast ctx (fun n e du M' =>
      go ctx B tabs tabs.ring bj.st bj.st bj.st bj.st n bj.fuel (packSt 0 0 1 n bj.W du bj.st e) am0 0 M')
      (UInt8.ofNat 1) 6 mk 0 bj.st M0).usize == 0

def jSearch (caps : List (List Nat)) (PRl : List Nat) (specs : List (Nat × Nat × Nat))
    (R : Rules) (V W bm fuel : Nat) (gs : List (Nat × Nat × Nat)) (js : Bool) (pa pb : Nat) : Bool :=
  let bj := buildJoint caps PRl specs R V W bm fuel gs js
  if pb == pa + 1 then runJointPart bj pa
  else par (runJointPart bj) pa pb

end SuperpermLowerBounds.SeedJ16.Bough
