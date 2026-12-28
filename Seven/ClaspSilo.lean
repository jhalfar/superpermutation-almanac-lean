import Seven.ClaspRake

-- Search loop adapted from LowerBounds/FastJ16Search.lean by Stefan Djokovic,
-- superpermutation-almanac-lean, commit d8beb42a47aed0ad5d844fea90c327b85500cafa.
/- Store second-piece entries lazily. Different closures of the first piece
   with the same remaining gain and budget can use the same price table. -/
namespace SuperpermLowerBounds.MeritJ16.ClaspSilo
open ClaspTally (Entry build)
open Hops (test maskL maskH)
open Cedar (Row book fetch trim sweep)
open Alpine (Bounds)
open ClaspBank (pass)
open KS (par)
open J15 (digs)
open J16 (Rules)
open FastK16 (baGetU8 baSetU8 baGetU16 baGetI64 packU16Arr packI64Arr u32_sub_one_lt)

open ClaspRake (room)

abbrev Group := Array (Thunk (Array (Thunk Entry)))

def group (ctx : MeritJ16Ctx) (a : Int64) (b : UInt32) : Group :=
  Array.ofFn (n := 8 * 96) fun k => Thunk.mk fun _ =>
    Array.ofFn (n := 85) fun d => Thunk.mk fun _ =>
      build ctx 1 (UInt32.ofNat (k.val / 96)) (UInt32.ofNat (k.val % 96)) (UInt32.ofNat d.val) a b

structure Table where
  first : ClaspTally.Table
  second : Array (Thunk Group)

def compile (ctx : MeritJ16Ctx) (V : Int64) (W : UInt32) : Table :=
  ⟨ClaspTally.compile ctx V W, Array.ofFn (n := 51 * 85) fun j => Thunk.mk fun _ =>
    group ctx (Int64.ofNat (j.val / 85)) (UInt32.ofNat (j.val % 85))⟩

def late (ctx : @& MeritJ16Ctx) (tab : @& Table) (i t r d : UInt32) (a : Int64) (b : UInt32) : Entry :=
  if i == 1 && 0 ≤ a && a ≤ 50 && b < 85 && t < 8 && r < 96 && d < 85 then
    let j := a.toInt.toNat * 85 + b.toNat
    if hj : j < tab.second.size then
      let g := tab.second[j].get
      let k := t.toNat * 96 + r.toNat
      if hk : k < g.size then
        let v := g[k].get
        if hd : d.toNat < v.size then v[d.toNat].get else build ctx i t r d a b
      else build ctx i t r d a b
    else build ctx i t r d a b
  else build ctx i t r d a b

@[inline] def find (ctx : @& MeritJ16Ctx) (tab : @& Table) (i t r d : UInt32) (a : Int64) (b : UInt32) : Entry :=
  if i == 0 then ClaspTally.find ctx tab.first i t r d a b else late ctx tab i t r d a b

def go (ctx : @& MeritJ16Ctx) (tab : @& Table) (backTab : @& Array Row) (a0 a1 a2 a3 prev fuel : UInt32) (st am pMM : UInt64) (M : ByteArray) : ByteArray :=
  if hf : fuel > 0 then
    let i : UInt32 := (st &&& 15).toUInt32
    let t : UInt32 := ((st >>> 4) &&& 15).toUInt32
    let r : UInt32 := ((st >>> 8) &&& 255).toUInt32
    let d : UInt32 := ((st >>> 16) &&& 255).toUInt32
    let b : UInt32 := ((st >>> 24) &&& 255).toUInt32
    let du : UInt32 := ((st >>> 32) &&& 15).toUInt32
    let z : UInt32 := ((st >>> 36) &&& 8191).toUInt32
    let q : UInt32 := ((st >>> 49) &&& 8191).toUInt32
    let info := find ctx tab i t r d (fstI64 am) b
    let entry := info.cell
    if test ctx entry i r q d then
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
        if compOkFast ctx i a y v (checkEarly ctx i r q d) &&
            (if c == 0 then 2 <= r && getLo ctx i <= d && d <= getHi ctx i && s3Contains ctx q z
             else m < v) &&
            (entry.finish && xcBase ctx i c t r d a b pm pM) then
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
                walkJFast ctx (fun n e du' M'' =>
                  go ctx tab backTab a1 a2 a3 q n fuel' (packSt ni 0 1 n y du' D e) nam 0 M'')
                  pmMark 6 mk du D M') M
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
          if entry.light && xrBase ctx 0 i c t r d a b pm pM && pass info.plain i pm pM then
            let nr := r + 1
            let mk := Seven.Thin.filter 1 (maskL ctx entry i t r d a b m')
            if mk == 0 then M1
            else
              let npm := if pm < fBase then pm else fBase
              let npM := if pM > fBase then pM else fBase
              let npMM := packI32Pair npm npM
              let mk := mk &&& room info.light fuel' npMM
              if mk == 0 then M1 else
              let s3Base := q.toUSize * 6
              loopU32 6 0 (fun idx M' =>
                let D := baGetU16 ctx.s3BA (s3Base + idx.toUSize)
                let row := fetch ctx backTab D
                let emk := trim ctx prev i q row (if ctx.js && row.c0 == cq then mk &&& 1 else mk)
                if D == cut || emk == 0 then M'
                else sweep ctx (fun n e du' M'' =>

                  go ctx tab backTab a1 a2 a3 q n fuel' (packSt i t nr (d + n) b du' z e) nam' npMM M'')
                  pmMark row emk du D M') M1
          else M1
        if M2.usize == 0 then M2
        else if entry.heavy && xrBase ctx 1 i c t r d a b pm pM && pass info.paid i pm pM then
          let nt1 := t + 1
          let nr := r + 1
          let mk := maskH ctx entry i t r d a b m'
          if mk == 0 then M2
          else
            let fp := fBase - ctx.ph
            let npm := if pm < fp then pm else fp
            let npM := if pM > fp then pM else fp
            let npMM := packI32Pair npm npM
            let mk := mk &&& room info.heavy fuel' npMM
            if mk == 0 then M2 else
            let s4Base := q.toUSize * 24
            loopU32 24 0 (fun idx M' =>
              let D := baGetU16 ctx.s4BA (s4Base + idx.toUSize)
              let row := fetch ctx backTab D
              let emk := if ctx.js && row.c0 == cq then mk &&& 1 else mk
              if D == cut || emk == 0 then M'
              else sweep ctx (fun n e du' M'' =>

                go ctx tab backTab a1 a2 a3 q n fuel' (packSt i nt1 nr (d + n) b du' z e) nam' npMM M'')
                pmMark row emk du D M') M2
        else M2
    else M
  else ByteArray.empty
termination_by fuel.toNat
decreasing_by all_goals exact u32_sub_one_lt hf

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
    let tab := compile ctx bj.V bj.W
    let backTab := book ctx
    let M0 := ByteArray.mk (Array.replicate bj.sz 0)
    let am0 := packI32Pair bj.V (-6)
    (walkJFast ctx (fun n e du M' =>
      go ctx tab backTab bj.st bj.st bj.st bj.st n bj.fuel (packSt 0 0 1 n bj.W du bj.st e) am0 0 M')
      (UInt8.ofNat 1) 6 mk 0 bj.st M0).usize == 0

def jSearch (caps : List (List Nat)) (PRl : List Nat) (specs : List (Nat × Nat × Nat))
    (R : Rules) (V W bm fuel : Nat) (gs : List (Nat × Nat × Nat)) (js : Bool) (pa pb : Nat) : Bool :=
  let bj := buildJoint caps PRl specs R V W bm fuel gs js
  if pb == pa + 1 then runJointPart bj pa
  else par (runJointPart bj) pa pb

end SuperpermLowerBounds.MeritJ16.ClaspSilo
