import Seven.SpliceKeep
import Seven.ScalarRideSound
import Seven.SlopeFuse
import Seven.SlopeTrace

/- The first-ring filtered Scalar joint search. The completeness proof follows
   Stefan Djokovic, d8beb42a47aed0ad5d844fea90c327b85500cafa,
   ScalarJ16Sound. A gate may use any of the three implementations under the same normalization. -/
namespace SuperpermLowerBounds.SlopeFuseSound
open ScalarRideSound
open ScalarJ16Sound
open S (PermW WLink DoorEq)
open PS (TRow IsSeq holesT linksT Closes SeqCapLt LinkK permCodes ciTab nxtTab sdTab encB capF idcF)
open KS (tabA tab2 look2 maxLe maxLeN par Good)
open J15 (valK wtK lk IsPieceW IsPieceC Cyc Sh blocksR clsCount clsCount_perm
  firstB lastB lastB_snoc flatJ blocksR_flatJ blocksR_append valK_append wtK_append
  rowOk_of_split Gate Early FinOk RowOk Bud vOf k3Ok k4Ok negInf sval pval bestF
  bestStep kdF loF hiF gprod digs GateL EarlyL Id1 MC MB)
open J16 (Q dq IsPieceV IsPieceCV JV CEV NF Rules vloF vhiF prevOn ordOn potF segF cn1F a2pF fG
  prevOk prevEnd xrF xcF RunOK BfOf RBfOf JAlong JAlongR)
open FastK16 (baGetU8 baSetU8 baGetU16 baGetI64 packU16Arr packI64Arr u32_sub_one_lt)
open ScalarJ16
open FastSound

theorem fuse_id (ctx : ScalarJ16Ctx) :
    ∀ (fuel : ℕ) (lim : Seven.RingSlope.Ratio) (pastA pastB pastC pastD prev : UInt32) (st am pMM : UInt64) (M : ByteArray),
      fuel < 2 ^ 32 → M.size < 2 ^ 32 → Id1 (Slope.go ctx lim pastA pastB pastC pastD prev (UInt32.ofNat fuel) st am pMM M) M := by
  have hbind : ∀ {M0 M1 : ByteArray} {f : ByteArray → ByteArray},
      M0.size < 2 ^ 32 → Id1 M1 M0 → Id1 (f M0) M0 → Id1 (if (M1.usize == 0) = true then M1 else f M1) M0 := by
    intro M0 M1 f hM0 h1 hf
    by_cases hz : (M1.usize == 0) = true
    · rw [ite_eq_left hz]
      have hlt : M1.size < 2 ^ 32 := by
        rcases h1 with h | h
        · omega
        · rw [h]; exact hM0
      exact Or.inl ((ba_usize_eq_zero_iff hlt).mp hz)
    · rw [ite_eq_right hz]
      rcases h1 with h | h
      · exact absurd ((ba_usize_eq_zero_iff (by omega)).mpr h) hz
      · rw [h]; exact hf
  have hite : ∀ {c : Prop} [Decidable c] {X Y M0 : ByteArray},
      Id1 X M0 → Id1 Y M0 → Id1 (if c then X else Y) M0 := by
    intro c _ X Y M0 hX hY; by_cases hc : c <;> simp [hc, hX, hY]
  intro fuel
  induction fuel with
  | zero =>
    intro lim pastA pastB pastC pastD prev st am pMM M _ _
    rw [Slope.go, dite_eq_right (by decide)]
    exact Or.inl ByteArray.size_empty
  | succ fuel ih =>
    intro lim pastA pastB pastC pastD prev st am pMM M hfuel hM
    have hpos : UInt32.ofNat (fuel + 1) > 0 := by
      change 0 < (UInt32.ofNat (fuel + 1)).toNat
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hfuel]; omega
    have hsub : UInt32.ofNat (fuel + 1) - 1 = UInt32.ofNat fuel := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_sub_of_le _ _ (by change 1 ≤ (UInt32.ofNat (fuel + 1)).toNat; rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hfuel]; omega),
        UInt32.toNat_ofNat', UInt32.toNat_ofNat', UInt32.toNat_one,
        Nat.mod_eq_of_lt hfuel, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [Slope.go, dite_eq_left hpos]
    set i : UInt32 := (st &&& 15).toUInt32
    set t : UInt32 := ((st >>> 4) &&& 15).toUInt32
    set r : UInt32 := ((st >>> 8) &&& 255).toUInt32
    set d : UInt32 := ((st >>> 16) &&& 255).toUInt32
    set b : UInt32 := ((st >>> 24) &&& 255).toUInt32
    set du : UInt32 := ((st >>> 32) &&& 15).toUInt32
    set z : UInt32 := ((st >>> 36) &&& 8191).toUInt32
    set q : UInt32 := ((st >>> 49) &&& 8191).toUInt32
    apply hite _ (Or.inr rfl)
    set fuel' := UInt32.ofNat (fuel + 1) - 1
    set a := fstI64 am
    set m := sndI64 am
    set pm := fstI64 pMM
    set pM := sndI64 pMM
    set c := getKd ctx i
    set wt := d + 6 * t
    set y := b - wt
    set v := vOfFast t r d
    set M1 :=
      if compOkFast ctx i a y v (checkEarly ctx i r q d) &&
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
              if Seven.RingSlope.accept lim i.toNat r.toNat d.toNat then (walkJFast ctx (fun n e du' M'' =>
                Slope.go ctx (Seven.RingSlope.advance lim i r d) pastB pastC pastD q n fuel' (packSt ni 0 1 n y du' D e) nam 0 M'')
                pmMark 6 mk du D M') else M') M
      else M
    apply hbind (M1 := M1) (f := fun M1 =>
      let m' := if m > v then m else v
      let nam' := packI32Pair a m'
      let pmMark := UInt8.ofNat (i.toNat + 1)
      let cq := if ctx.js then baGetU16 ctx.b2CiBA q.toUSize else 9999
      let fBase := ctx.pa * u32ToI64 r - ctx.pb * u32ToI64 d - ctx.ph2 * u32ToI64 t
      let M2 :=
        if k3OkFast ctx i c t r d a b y v && xrFast ctx 0 i c t r d a b pm pM then
          let nr := r + 1
          let mk := Seven.Thin.filter 1 (computeMask ctx i t nr d a b m')
          if mk == 0 then M1
          else
            let npm := if pm < fBase then pm else fBase
            let npM := if pM > fBase then pM else fBase
            let npMM := packI32Pair npm npM
            let s3Base := q.toUSize * 6
            loopU32 6 0 (fun idx M' =>
              let D := baGetU16 ctx.s3BA (s3Base + idx.toUSize)
              let emk := Ride.trim ctx prev i q D (if ctx.js && baGetU16 ctx.ciBA D.toUSize == cq then mk &&& 1 else mk)
              if D == (if c != 0 && 5 ≤ r then baGetU16 ctx.nxtBA pastA.toUSize else 9999) || emk == 0 then M'
              else walkJFast ctx (fun n e du' M'' =>
                Slope.go ctx (Seven.RingSlope.advance lim i r d) pastB pastC pastD q n fuel' (packSt i t nr (d + n) b du' z e) nam' npMM M'')
                pmMark 6 emk du D M') M1
        else M1
      if M2.usize == 0 then M2
      else if k4OkFast ctx i c t a y v && xrFast ctx 1 i c t r d a b pm pM then
        let nt1 := t + 1
        let nr := r + 1
        let mk := computeMask ctx i nt1 nr d a b m'
        if mk == 0 then M2
        else
          let fp := fBase - ctx.ph
          let npm := if pm < fp then pm else fp
          let npM := if pM > fp then pM else fp
          let npMM := packI32Pair npm npM
          let s4Base := q.toUSize * 24
          loopU32 24 0 (fun idx M' =>
            let D := baGetU16 ctx.s4BA (s4Base + idx.toUSize)
            let emk := if ctx.js && baGetU16 ctx.ciBA D.toUSize == cq then mk &&& 1 else mk
            if D == (if c != 0 && 5 ≤ r then baGetU16 ctx.nxtBA pastA.toUSize else 9999) || emk == 0 then M'
            else walkJFast ctx (fun n e du' M'' =>
              Slope.go ctx (Seven.RingSlope.advance lim i r d) pastB pastC pastD q n fuel' (packSt i nt1 nr (d + n) b du' z e) nam' npMM M'')
              pmMark 6 emk du D M') M2
      else M2) hM
    · dsimp only [M1]
      apply hite _ (Or.inr rfl)
      apply hite (Or.inl ByteArray.size_empty)
      apply hite (Or.inr rfl)
      exact loopU32_id 5040 _ (fun D M' hM' =>
        hite (walkJFast_id ctx _ (fun n e du' M'' hM'' => by rw [hsub]; exact ih (Seven.RingSlope.advance lim i r d) pastB pastC pastD q n _ _ _ M'' (by omega) hM'') _ 6 _ _ D M' (by decide) hM') (Or.inr rfl))
        _ 0 M rfl hM
    · set m' := if m > v then m else v
      set nam' := packI32Pair a m'
      set pmMark := UInt8.ofNat (i.toNat + 1)
      set cq := if ctx.js then baGetU16 ctx.b2CiBA q.toUSize else 9999
      set fBase := ctx.pa * u32ToI64 r - ctx.pb * u32ToI64 d - ctx.ph2 * u32ToI64 t
      set M2 :=
        if k3OkFast ctx i c t r d a b y v && xrFast ctx 0 i c t r d a b pm pM then
          let nr := r + 1
          let mk := Seven.Thin.filter 1 (computeMask ctx i t nr d a b m')
          if mk == 0 then M
          else
            let npm := if pm < fBase then pm else fBase
            let npM := if pM > fBase then pM else fBase
            let npMM := packI32Pair npm npM
            let s3Base := q.toUSize * 6
            loopU32 6 0 (fun idx M' =>
              let D := baGetU16 ctx.s3BA (s3Base + idx.toUSize)
              let emk := Ride.trim ctx prev i q D (if ctx.js && baGetU16 ctx.ciBA D.toUSize == cq then mk &&& 1 else mk)
              if D == (if c != 0 && 5 ≤ r then baGetU16 ctx.nxtBA pastA.toUSize else 9999) || emk == 0 then M'
              else walkJFast ctx (fun n e du' M'' =>
                Slope.go ctx (Seven.RingSlope.advance lim i r d) pastB pastC pastD q n fuel' (packSt i t nr (d + n) b du' z e) nam' npMM M'')
                pmMark 6 emk du D M') M
        else M
      apply hbind (M1 := M2) (f := fun M2 =>
        if k4OkFast ctx i c t a y v && xrFast ctx 1 i c t r d a b pm pM then
          let nt1 := t + 1
          let nr := r + 1
          let mk := computeMask ctx i nt1 nr d a b m'
          if mk == 0 then M2
          else
            let fp := fBase - ctx.ph
            let npm := if pm < fp then pm else fp
            let npM := if pM > fp then pM else fp
            let npMM := packI32Pair npm npM
            let s4Base := q.toUSize * 24
            loopU32 24 0 (fun idx M' =>
              let D := baGetU16 ctx.s4BA (s4Base + idx.toUSize)
              let emk := if ctx.js && baGetU16 ctx.ciBA D.toUSize == cq then mk &&& 1 else mk
              if D == (if c != 0 && 5 ≤ r then baGetU16 ctx.nxtBA pastA.toUSize else 9999) || emk == 0 then M'
              else walkJFast ctx (fun n e du' M'' =>
                Slope.go ctx (Seven.RingSlope.advance lim i r d) pastB pastC pastD q n fuel' (packSt i nt1 nr (d + n) b du' z e) nam' npMM M'')
                pmMark 6 emk du D M') M2
        else M2) hM
      · dsimp only [M2]
        apply hite _ (Or.inr rfl)
        apply hite (Or.inr rfl)
        exact loopU32_id 6 _ (fun idx M' hM' =>
          hite (Or.inr rfl) (walkJFast_id ctx _ (fun n e du' M'' hM'' => by rw [hsub]; exact ih (Seven.RingSlope.advance lim i r d) pastB pastC pastD q n _ _ _ M'' (by omega) hM'') _ 6 _ _ _ M' (by decide) hM'))
          _ 0 M rfl hM
      · apply hite _ (Or.inr rfl)
        apply hite (Or.inr rfl)
        exact loopU32_id 24 _ (fun idx M' hM' =>
          hite (Or.inr rfl) (walkJFast_id ctx _ (fun n e du' M'' hM'' => by rw [hsub]; exact ih (Seven.RingSlope.advance lim i r d) pastB pastC pastD q n _ _ _ M'' (by omega) hM'') _ 6 _ _ _ M' (by decide) hM'))
          _ 0 M rfl hM

private theorem noJSAlongJ_of_noJS_piece :
    ∀ (S : List TRow) (rest : List TRow) (last : List ℕ) (hlast_row : TRow)
      (hne : hlast_row.2 ≠ []) (heq : hlast_row.2.getLast hne = last),
      K16.NoJS 7 (hlast_row :: S) →
      (∀ x ∈ S, x.1 ≤ 1) →
      (∀ x ∈ S, x.2 ≠ []) →
      (∀ l, (∃ r ∈ S, ∃ hne' : r.2 ≠ [], r.2.getLast hne' = l) ∨ l = last → NoJSAlongJ l rest) →
      NoJSAlongJ last (S ++ rest)
  | [], rest, last, _, _, _, _, _, _, hrest => hrest last (Or.inr rfl)
  | (kd, []) :: _, _, _, _, _, _, _, _, hneS, _ => absurd rfl (hneS _ List.mem_cons_self)
  | (kd, v :: R) :: S', rest, last, hlast_row, hne, heq, hno, hle1, hneS, hrest => by
    have hkd : kd ≤ 1 := hle1 _ List.mem_cons_self
    have hstep : v ~r K16.tau2 7 last → R = [] := by
      intro hrot
      cases R with
      | nil => rfl
      | cons f F =>
        exact absurd ⟨hne, v, f, F, rfl, by rw [heq]; exact hrot⟩ (hno [] hlast_row (kd, v :: f :: F) S' rfl)
    have hno' : K16.NoJS 7 ((kd, v :: R) :: S') := fun U R0 R1 W h =>
      hno (hlast_row :: U) R0 R1 W (by simp [h])
    have ih := noJSAlongJ_of_noJS_piece S' rest ((v :: R).getLast (List.cons_ne_nil v R)) (kd, v :: R)
      (List.cons_ne_nil v R) rfl hno'
      (fun x hx => hle1 x (List.mem_cons_of_mem _ hx))
      (fun x hx => hneS x (List.mem_cons_of_mem _ hx))
      (fun l hl => hrest l (by
        rcases hl with ⟨r, hr, hrne, hrl⟩ | rfl
        · exact Or.inl ⟨r, List.mem_cons_of_mem _ hr, hrne, hrl⟩
        · exact Or.inl ⟨(kd, v :: R), List.mem_cons_self, List.cons_ne_nil v R, rfl⟩))
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hkd with rfl | rfl
    · exact ⟨hstep, ih⟩
    · exact ⟨hstep, ih⟩

set_option maxHeartbeats 600000 in
private theorem capF_le_of_hcaps {caps : List (List ℕ)} (hcaps : ∀ row ∈ caps, ∀ v ∈ row, v ≤ 200)
    (t x : ℕ) : capF caps t x ≤ 200 := by
  unfold capF
  by_cases ht : t < caps.length
  · have h1 : caps.getD t [] = caps[t]'ht := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
    rw [h1]
    by_cases hx : x < (caps[t]'ht).length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some]
      exact hcaps _ (List.getElem_mem ht) _ (List.getElem_mem hx)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact Nat.zero_le _
  · have h1 : caps.getD t [] = [] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [h1]; exact Nat.zero_le _

private theorem PRl_getD_le_of_hPR {PRl : List ℕ} (hPR : ∀ v ∈ PRl, v ≤ 200) (x : ℕ) : PRl.getD x 0 ≤ 200 := by
  by_cases hx : x < PRl.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some]
    exact hPR _ (List.getElem_mem hx)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact Nat.zero_le _

private theorem pieceLenOk_piece :
    ∀ (S rest : List TRow) (r : ℕ), r + S.length < 250 → (∀ x ∈ S, x.1 ≤ 1) →
      (∀ r', r' = r + S.length → PieceLenOk r' rest) → PieceLenOk r (S ++ rest)
  | [], rest, r, _, _, hrest => hrest r (by simp)
  | (kd, Q) :: S', rest, r, hlen, hle1, hrest => by
    have hkd : kd ≤ 1 := hle1 _ List.mem_cons_self
    have ih := pieceLenOk_piece S' rest (r + 1) (by simp only [List.length_cons] at hlen; omega)
      (fun x hx => hle1 x (List.mem_cons_of_mem _ hx))
      (fun r' hr' => hrest r' (by simp only [List.length_cons]; omega))
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hkd with rfl | rfl
    · exact ⟨by omega, ih⟩
    · exact ⟨by omega, ih⟩

private theorem pieceLenOk_flatJ :
    ∀ (Post : List (List TRow)),
      (∀ L ∈ Post, L.length < 250 ∧ (∀ x ∈ L, x.1 ≤ 1) ∧ L ≠ []) →
      ∀ r < 250, PieceLenOk r (flatJ Post)
  | [], _, r, hr => hr
  | L :: Post', hP, r, hr => by
    have ⟨hlen, hle1, hne⟩ := hP L List.mem_cons_self
    obtain ⟨⟨kd0, Q0⟩, S', rfl⟩ := List.exists_cons_of_ne_nil hne
    show PieceLenOk r ((2, Q0) :: (S' ++ flatJ Post'))
    refine ⟨hr, pieceLenOk_piece S' (flatJ Post') 1 (by simp only [List.length_cons] at hlen; omega)
      (fun x hx => hle1 x (List.mem_cons_of_mem _ hx)) (fun r' hr' => ?_)⟩
    exact pieceLenOk_flatJ Post' (fun M hM => hP M (List.mem_cons_of_mem _ hM)) r' (by simp only [List.length_cons] at hlen; omega)

set_option maxHeartbeats 1500000 in
theorem fuse_complete {caps PRl qs R W bm gs js tp ctx}
    (hvc : ValidJCtx caps PRl qs R W bm gs js tp ctx)
    (hnp : qs.length ≤ 10) (hW : W ≤ 200) (hS : maxLeN (kdF (qs.map Prod.fst)) qs.length ≤ 14)
    (hbm_lt : bm < 16)
    (hcaps : ∀ row ∈ caps, ∀ v ∈ row, v ≤ 200) (hPR : ∀ v ∈ PRl, v ≤ 200)
    (habh : R.pa ≤ 100 ∧ R.pb ≤ 100 ∧ R.ph ≤ 100) (hrp_lt : R.rp < 256) (hoi_lt : R.oi < 256)
    (hoi_ne : R.oi + 1 < qs.length → kdF (qs.map Prod.fst) R.oi ≠ 0)
    (hvlo_bd : ∀ i < qs.length, -2 ^ 27 ≤ vloF R i ∧ vloF R i ≤ 2 ^ 27)
    (hvhi_bd : ∀ i < qs.length, -2 ^ 27 ≤ vhiF R i ∧ vhiF R i ≤ 2 ^ 27)
    (hspecs_lt : ∀ j < qs.length, loF (qs.map Prod.fst) j < 256 ∧ hiF (qs.map Prod.fst) j < 256)
    (hRun : RunOK 7 qs W (maxLeN (kdF (qs.map Prod.fst)) qs.length) (capF caps) (fun x => PRl.getD x 0)
      (kdF (qs.map Prod.fst)) (loF (qs.map Prod.fst)) (hiF (qs.map Prod.fst))
      (fun i y x => decide (x ≤ BfOf 7 (capF caps) (fun x => PRl.getD x 0) qs i y))
      (fun i u y x => decide (x ≤ bestStep (capF caps) (fun x => PRl.getD x 0) 6 (u + 1, 0, 0)
        (BfOf 7 (capF caps) (fun x => PRl.getD x 0) qs i) y))
      (fun i b r d x => decide (x ≤ fG (capF caps) (fun x => PRl.getD x 0)
          (BfOf 7 (capF caps) (fun x => PRl.getD x 0) qs i) (loF (qs.map Prod.fst) i) (hiF (qs.map Prod.fst) i) (vloF R i) b r d) &&
        (!R.clip || decide (0 ≤ fG (capF caps) (fun x => PRl.getD x 0)
          (BfOf 7 (capF caps) (fun x => PRl.getD x 0) qs i) (loF (qs.map Prod.fst) i) (hiF (qs.map Prod.fst) i) (vloF R i) b r d)))
      R) :
    ∀ (rest : List TRow) (fuel : ℕ) (lim : Seven.RingSlope.Ratio) (pastA pastB pastC pastD : List ℕ) (prev : UInt32) (i t r d b du : ℕ) (a m pm pM : ℤ)
      (z last : List ℕ) (usedA usedC : List (List ℕ)) (M : ByteArray),
      fuel < 2 ^ 31 →
      i < qs.length → t < 16 → PieceLenOk r rest → d ≤ b → b ≤ W → d + 6 * t ≤ b → du ≤ bm →
      (kdF (qs.map Prod.fst) i ≠ 0 → t < kdF (qs.map Prod.fst) i) →
      -2 ^ 25 + ((qs.length - i : ℕ) : ℤ) * 1000 ≤ a → a ≤ 2 ^ 25 - ((qs.length - i : ℕ) : ℤ) * 1000 →
      -1000 ≤ m → m ≤ 1000 →
      -200200 ≤ pm → pm ≤ 200200 →
      -200200 ≤ pM → pM ≤ 200200 →
      PermW 7 last → PermW 7 z →
      (∀ u ∈ usedA, PermW 7 u) → (∀ u ∈ usedC, PermW 7 u) →
      M.size = (permCodes 7 7).length →
      PS.MInv (encB 7) (fun j => (ciTab 7 (permCodes 7 7))[j]!) M usedA →
      MC (encB 7) (fun j => (ciTab 7 (permCodes 7 7))[j]!) M (UInt8.ofNat (i + 1)) usedC →
      MB M (i + 1) →
      Bud bm du usedA (blocksR rest) →
      (js = true → NoJSAlongJ last rest) → Seven.Rim.Clear rest → Seven.JointSlide.Valid qs i prev.toNat last rest →
      Seven.Splice.Ready qs i r pastA pastB pastC pastD last rest →
      Seven.RingSlope.Allowed lim i r d rest →
      JAlongR 7 qs (capF caps) (fun x => PRl.getD x 0) (encB 7)
        (kdF (qs.map Prod.fst)) (loF (qs.map Prod.fst)) (hiF (qs.map Prod.fst))
        (fun i y x => decide (x ≤ BfOf 7 (capF caps) (fun x => PRl.getD x 0) qs i y))
        (fun i u y x => decide (x ≤ bestStep (capF caps) (fun x => PRl.getD x 0) 6 (u + 1, 0, 0)
          (BfOf 7 (capF caps) (fun x => PRl.getD x 0) qs i) y))
        (fun i b r d x => decide (x ≤ fG (capF caps) (fun x => PRl.getD x 0)
            (BfOf 7 (capF caps) (fun x => PRl.getD x 0) qs i) (loF (qs.map Prod.fst) i) (hiF (qs.map Prod.fst) i) (vloF R i) b r d) &&
          (!R.clip || decide (0 ≤ fG (capF caps) (fun x => PRl.getD x 0)
            (BfOf 7 (capF caps) (fun x => PRl.getD x 0) qs i) (loF (qs.map Prod.fst) i) (hiF (qs.map Prod.fst) i) (vloF R i) b r d)))
        R (GateL gs tp) (EarlyL gs tp) i t r d a b m pm pM z last usedC rest →
      (Slope.go ctx lim (UInt32.ofNat (encB 7 pastA)) (UInt32.ofNat (encB 7 pastB)) (UInt32.ofNat (encB 7 pastC)) (UInt32.ofNat (encB 7 pastD)) prev (UInt32.ofNat fuel)
        (packSt (UInt32.ofNat i) (UInt32.ofNat t) (UInt32.ofNat r) (UInt32.ofNat d)
          (UInt32.ofNat b) (UInt32.ofNat du) (UInt32.ofNat (encB 7 z)) (UInt32.ofNat (encB 7 last)))
        (packI32Pair (Int64.ofInt a) (Int64.ofInt m))
        (packI32Pair (Int64.ofInt pm) (Int64.ofInt pM)) M).size = 0 := by
  have hsz_le := permCodes7_length_le
  have hEnc := PS.encB_enc 7 (by omega) (by omega)
  have hkd_le_all : ∀ j < qs.length, kdF (qs.map Prod.fst) j ≤ maxLeN (kdF (qs.map Prod.fst)) qs.length := by
    intro j hj
    have haux : ∀ n, ∀ j ≤ n, kdF (qs.map Prod.fst) j ≤ maxLeN (kdF (qs.map Prod.fst)) n := by
      intro n; induction n with
      | zero =>
        intro j hj
        have hj0 : j = 0 := by omega
        rw [hj0]; exact le_refl _
      | succ n ih =>
        intro j hj; by_cases h : j = n + 1
        · subst h; exact le_max_right _ _
        · exact le_trans (ih j (by omega)) (le_max_left _ _)
    exact haux qs.length j (by omega)
  intro rest
  induction rest with
  | nil =>
    intro fuel lim pastA pastB pastC pastD prev i t r d b du a m pm pM z last usedA usedC M hfuel hi ht hr hd hb hwt hdu ht_le
      ha1 ha2 hm1 hm2 hpm1 hpm2 hpM1 hpM2 hlast hz husedA husedC hMsz hM hC hB hbud hjsA hclean hslide htrail hseed halong
    cases fuel with
    | zero => rw [Slope.go, dite_eq_right (by decide)]; exact ByteArray.size_empty
    | succ fuel =>
      obtain ⟨hG, hfin, hlast_np, hav, hxc⟩ := halong
      have hr_lt250 : r < 250 := hr
      have hf_pos : UInt32.ofNat (fuel + 1) > 0 := by
        change 0 < (UInt32.ofNat (fuel + 1)).toNat; rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
      have hz_lt : encB 7 z < 8192 := by have := encB_lt hz; omega
      have hq_lt : encB 7 last < 8192 := by have := encB_lt hlast; omega
      obtain ⟨ui, ut, ur, ud, ub, udu, uz, uq⟩ := packSt_unpack (by omega : i < 16) ht (by omega : r < 256)
        (by omega : d < 256) (by omega : b < 256) (by omega : du < 16) hz_lt hq_lt
      obtain ⟨ua, um⟩ := packI32Pair_unpack (by omega : -2 ^ 30 ≤ a) (by omega : a ≤ 2 ^ 30)
        (by omega : -2 ^ 30 ≤ m) (by omega : m ≤ 2 ^ 30)
      obtain ⟨upm, upM⟩ := packI32Pair_unpack (by omega : -2 ^ 30 ≤ pm) (by omega : pm ≤ 2 ^ 30)
        (by omega : -2 ^ 30 ≤ pM) (by omega : pM ≤ 2 ^ 30)
      rw [Slope.go, dite_eq_left hf_pos]; dsimp only
      rw [ui, ut, ur, ud, ub, udu, uz, uq, hvc.hgate i r (encB 7 last) d (by omega) (by omega) hq_lt (by omega) hG,
        ite_eq_left rfl, ua, um, upm, upM, hvc.hkd i hi, vOfFast_eq ht (by omega) (by omega)]
      have hwt_u : UInt32.ofNat d + 6 * UInt32.ofNat t = UInt32.ofNat (d + 6 * t) := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_ofNat', UInt32.toNat_ofNat', UInt32.toNat_ofNat',
          show (6 : UInt32).toNat = 6 from rfl, Nat.mod_eq_of_lt (by omega : d < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : t < 2 ^ 32), Nat.mod_eq_of_lt (by omega : 6 * t < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : d + 6 * t < 2 ^ 32)]
      have hy_u : UInt32.ofNat b - UInt32.ofNat (d + 6 * t) = UInt32.ofNat (b - (d + 6 * t)) := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_sub_of_le _ _ (by change (UInt32.ofNat (d + 6 * t)).toNat ≤ (UInt32.ofNat b).toNat; rw [UInt32.toNat_ofNat', UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega),
          UInt32.toNat_ofNat', UInt32.toNat_ofNat', UInt32.toNat_ofNat',
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hwt_u, hy_u]
      have hcomp := compOkFast_of_compOk hvc hnp hW hcaps hPR (y := b - (d + 6 * t)) (a := a) (v := vOf 6 t r d) hi (by omega) (by omega) (by omega)
        (by unfold vOf; omega) (by unfold vOf; omega) (by rw [ite_eq_left hlast_np]; exact hav)
        (eOk := checkEarly ctx (UInt32.ofNat i) (UInt32.ofNat r) (UInt32.ofNat (encB 7 last)) (UInt32.ofNat d))
      have hshape : (if (UInt32.ofNat (kdF (qs.map Prod.fst) i) == 0) = true then
          decide (2 ≤ UInt32.ofNat r) && decide (getLo ctx (UInt32.ofNat i) ≤ UInt32.ofNat d) &&
          decide (UInt32.ofNat d ≤ getHi ctx (UInt32.ofNat i)) &&
          s3Contains ctx (UInt32.ofNat (encB 7 last)) (UInt32.ofNat (encB 7 z))
        else decide (Int64.ofInt m < Int64.ofInt (vOf 6 t r d))) = true := by
        unfold FinOk at hfin
        by_cases hc0 : kdF (qs.map Prod.fst) i = 0
        · rw [ite_eq_left (by simp [hc0])]; rw [ite_eq_left hc0] at hfin
          obtain ⟨hr2, hlo, hhi, hcl⟩ := hfin
          rw [hvc.hlo i hi, hvc.hhi i hi, s3Contains_true hvc hlast hz hcl]
          simp only [Bool.and_eq_true, decide_eq_true_eq, and_true]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · change (2 : UInt32).toNat ≤ (UInt32.ofNat r).toNat
            rw [show (2 : UInt32).toNat = 2 from rfl, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hr2
          · change (UInt32.ofNat (loF (qs.map Prod.fst) i)).toNat ≤ (UInt32.ofNat d).toNat
            rw [UInt32.toNat_ofNat', UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hlo
          · change (UInt32.ofNat d).toNat ≤ (UInt32.ofNat (hiF (qs.map Prod.fst) i)).toNat
            have hhi_lt : hiF (qs.map Prod.fst) i < 2 ^ 32 := by have := (hspecs_lt i hi).2; omega
            rw [UInt32.toNat_ofNat', UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hhi_lt]; exact hhi
        · have hcne : ¬ (UInt32.ofNat (kdF (qs.map Prod.fst) i) == 0) = true := by
            simp only [beq_iff_eq]; intro h; have := congrArg UInt32.toNat h
            rw [UInt32.toNat_ofNat', UInt32.toNat_zero, Nat.mod_eq_of_lt (by have := hkd_le_all i hi; omega)] at this; exact hc0 this
          rw [ite_eq_right hcne]; rw [ite_eq_right hc0] at hfin
          rw [decide_eq_true_eq, Int64.lt_iff_toInt_lt, int64_toInt_ofInt (by omega) (by omega),
            int64_toInt_ofInt (by unfold vOf; omega) (by unfold vOf; omega)]
          exact hfin
      have hxcf := xcFast_of_xcF hvc hnp hW hS hcaps hPR habh hrp_lt hoi_lt hvlo_bd hvhi_bd
        hi ht (by omega) (by omega) hb hwt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (hkd_le_all i hi) hxc
      have hi1_np : (UInt32.ofNat i + 1 == ctx.np) = true := by
        rw [hvc.hnp, beq_iff_eq]; apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat', UInt32.toNat_one,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hlast_np
      rw [hcomp, hshape, hxcf, ite_eq_left (show (true && true && true) = true from rfl), ite_eq_left hi1_np,
        ite_eq_left (show (ByteArray.empty.usize == 0) = true from rfl)]
      exact ByteArray.size_empty
  | cons row rest' ih =>
    intro fuel lim pastA pastB pastC pastD prev i t r d b du a m pm pM z last usedA usedC M hfuel hi ht hr hd hb hwt hdu ht_le
      ha1 ha2 hm1 hm2 hpm1 hpm2 hpM1 hpM2 hlast hz husedA husedC hMsz hM hC hB hbud hjsA hclean hslide htrail hseed halong
    cases fuel with
    | zero => rw [Slope.go, dite_eq_right (by decide)]; exact ByteArray.size_empty
    | succ fuel =>
      rcases row with ⟨kd, Q⟩
      cases Q with
      | nil => exact False.elim halong
      | cons v R0 =>
        have hf_pos : UInt32.ofNat (fuel + 1) > 0 := by
          change 0 < (UInt32.ofNat (fuel + 1)).toNat; rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
        have hf_sub : UInt32.ofNat (fuel + 1) - 1 = UInt32.ofNat fuel := by
          apply UInt32.toNat_inj.mp
          rw [UInt32.toNat_sub_of_le _ _ (by change 1 ≤ (UInt32.ofNat (fuel + 1)).toNat; rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega),
            UInt32.toNat_ofNat', UInt32.toNat_ofNat', UInt32.toNat_one, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have hz_lt : encB 7 z < 8192 := by have := encB_lt hz; omega
        have hq_lt : encB 7 last < 8192 := by have := encB_lt hlast; omega
        have hr_lt250 : r < 250 := by
          match kd with
          | 0 => exact hr.1
          | 1 => exact hr.1
          | _ + 2 => exact hr.1
        obtain ⟨ui, ut, ur, ud, ub, udu, uz, uq⟩ := packSt_unpack (by omega : i < 16) ht (by omega : r < 256)
          (by omega : d < 256) (by omega : b < 256) (by omega : du < 16) hz_lt hq_lt
        obtain ⟨ua, um⟩ := packI32Pair_unpack (by omega : -2 ^ 30 ≤ a) (by omega : a ≤ 2 ^ 30)
          (by omega : -2 ^ 30 ≤ m) (by omega : m ≤ 2 ^ 30)
        obtain ⟨upm, upM⟩ := packI32Pair_unpack (by omega : -2 ^ 30 ≤ pm) (by omega : pm ≤ 2 ^ 30)
          (by omega : -2 ^ 30 ≤ pM) (by omega : pM ≤ 2 ^ 30)
        have hwt_u : UInt32.ofNat d + 6 * UInt32.ofNat t = UInt32.ofNat (d + 6 * t) := by
          apply UInt32.toNat_inj.mp
          rw [UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_ofNat', UInt32.toNat_ofNat', UInt32.toNat_ofNat',
            show (6 : UInt32).toNat = 6 from rfl, Nat.mod_eq_of_lt (by omega : d < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : t < 2 ^ 32), Nat.mod_eq_of_lt (by omega : 6 * t < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : d + 6 * t < 2 ^ 32)]
        have hy_u : UInt32.ofNat b - UInt32.ofNat (d + 6 * t) = UInt32.ofNat (b - (d + 6 * t)) := by
          apply UInt32.toNat_inj.mp
          rw [UInt32.toNat_sub_of_le _ _ (by change (UInt32.ofNat (d + 6 * t)).toNat ≤ (UInt32.ofNat b).toNat; rw [UInt32.toNat_ofNat', UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega),
            UInt32.toNat_ofNat', UInt32.toNat_ofNat', UInt32.toNat_ofNat',
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have hbud_eq : blocksR ((kd, v :: R0) :: rest') = (v :: R0) ++ blocksR rest' := by simp [blocksR]
        rw [hbud_eq] at hbud
        have hv_bd : -2 ^ 20 ≤ vOf 6 t r d ∧ vOf 6 t r d ≤ 2 ^ 20 := by unfold vOf; omega
        have hpa_bd : (0 : ℤ) ≤ R.pa ∧ (R.pa : ℤ) ≤ 100 := ⟨by positivity, by exact_mod_cast habh.1⟩
        have hpb_bd : (0 : ℤ) ≤ R.pb ∧ (R.pb : ℤ) ≤ 100 := ⟨by positivity, by exact_mod_cast habh.2.1⟩
        have hph_bd : (0 : ℤ) ≤ R.ph ∧ (R.ph : ℤ) ≤ 100 := ⟨by positivity, by exact_mod_cast habh.2.2⟩
        have hm_ar : (0 : ℤ) ≤ (R.pa : ℤ) * r ∧ (R.pa : ℤ) * r ≤ 25600 :=
          ⟨by positivity, Int.mul_le_mul hpa_bd.2 (by omega : (r : ℤ) ≤ 256) (by omega) (by omega)⟩
        have hm_bd : (0 : ℤ) ≤ (R.pb : ℤ) * d ∧ (R.pb : ℤ) * d ≤ 25600 :=
          ⟨by positivity, Int.mul_le_mul hpb_bd.2 (by omega : (d : ℤ) ≤ 256) (by omega) (by omega)⟩
        have hm_ht : (0 : ℤ) ≤ 2 * (R.ph : ℤ) * t ∧ 2 * (R.ph : ℤ) * t ≤ 3200 :=
          ⟨by positivity, Int.mul_le_mul (by omega : 2 * (R.ph : ℤ) ≤ 200) (by omega : (t : ℤ) ≤ 16) (by omega) (by omega)⟩
        have hfBase_eq : ctx.pa * u32ToI64 (UInt32.ofNat r) - ctx.pb * u32ToI64 (UInt32.ofNat d) -
            ctx.ph2 * u32ToI64 (UInt32.ofNat t) = Int64.ofInt (potF R.pa R.pb R.ph 0 t r d) := by
          rw [hvc.hpa, hvc.hpb, hvc.hph2, u32ToI64, u32ToI64, u32ToI64,
            u32_toInt64_ofNat (by omega), u32_toInt64_ofNat (by omega), u32_toInt64_ofNat (by omega),
            int64_ofInt_mul (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
            int64_ofInt_mul (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
            int64_ofInt_mul (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
            int64_ofInt_sub (by omega) (by omega) (by omega) (by omega),
            int64_ofInt_sub (by omega) (by omega) (by omega) (by omega)]
          congr 1; unfold potF; push_cast; ring
        have hfBase_bd : -200000 ≤ potF R.pa R.pb R.ph 0 t r d ∧ potF R.pa R.pb R.ph 0 t r d ≤ 200000 := by
          unfold potF; omega
        have hm'_eq : (if Int64.ofInt m > Int64.ofInt (vOf 6 t r d) then Int64.ofInt m else Int64.ofInt (vOf 6 t r d)) =
            Int64.ofInt (max m (vOf 6 t r d)) := by
          by_cases hgt : vOf 6 t r d < m
          · rw [ite_eq_left (by rw [gt_iff_lt, Int64.lt_iff_toInt_lt, int64_toInt_ofInt (by omega) (by omega), int64_toInt_ofInt (by omega) (by omega)]; exact hgt),
              max_eq_left (le_of_lt hgt)]
          · rw [ite_eq_right (by rw [gt_iff_lt, Int64.lt_iff_toInt_lt, int64_toInt_ofInt (by omega) (by omega), int64_toInt_ofInt (by omega) (by omega)]; exact hgt),
              max_eq_right (by omega)]

        have hbind_id : ∀ {M1 : ByteArray} (f : ByteArray → ByteArray),
            Id1 M1 M → (f M).size = 0 → (if (M1.usize == 0) = true then M1 else f M1).size = 0 := by
          intro M1 f hid hf
          by_cases hz : (M1.usize == 0) = true
          · rw [ite_eq_left hz]
            have hlt : M1.size < 2 ^ 32 := by
              rcases hid with h | h
              · omega
              · rw [h]; omega
            exact (ba_usize_eq_zero_iff hlt).mp hz
          · rw [ite_eq_right hz]
            rcases hid with h | h
            · exact absurd ((ba_usize_eq_zero_iff (by omega)).mpr h) hz
            · rw [h]; exact hf
        have hite : ∀ {c : Prop} [Decidable c] {X Y M0 : ByteArray}, Id1 X M0 → Id1 Y M0 → Id1 (if c then X else Y) M0 := by
          intro c _ X Y M0 hX hY; split_ifs <;> assumption
        have hid_M1 : Id1 (if ((compOkFast ctx (UInt32.ofNat i) (Int64.ofInt a) (UInt32.ofNat (b - (d + 6 * t))) (Int64.ofInt (vOf 6 t r d))
              (checkEarly ctx (UInt32.ofNat i) (UInt32.ofNat r) (UInt32.ofNat (encB 7 last)) (UInt32.ofNat d)) &&
              if (getKd ctx (UInt32.ofNat i) == 0) = true then
                decide (2 ≤ UInt32.ofNat r) && decide (getLo ctx (UInt32.ofNat i) ≤ UInt32.ofNat d) &&
                decide (UInt32.ofNat d ≤ getHi ctx (UInt32.ofNat i)) && s3Contains ctx (UInt32.ofNat (encB 7 last)) (UInt32.ofNat (encB 7 z))
              else decide (Int64.ofInt m < Int64.ofInt (vOf 6 t r d))) &&
              xcFast ctx (UInt32.ofNat i) (getKd ctx (UInt32.ofNat i)) (UInt32.ofNat t) (UInt32.ofNat r) (UInt32.ofNat d)
                (Int64.ofInt a) (UInt32.ofNat b) (Int64.ofInt pm) (Int64.ofInt pM)) = true then
            if (UInt32.ofNat i + 1 == ctx.np) = true then ByteArray.empty
            else if (computeMask ctx (UInt32.ofNat i + 1) 0 1 0 (Int64.ofInt a - Int64.ofInt (vOf 6 t r d))
                (UInt32.ofNat (b - (d + 6 * t))) (-6) == 0) = true then M
            else loopU32 5040 0 (fun D M' => if Seven.RingSlope.accept lim (UInt32.ofNat i).toNat (UInt32.ofNat r).toNat (UInt32.ofNat d).toNat then (walkJFast ctx (fun n e du' M'' =>
              Slope.go ctx (Seven.RingSlope.advance lim (UInt32.ofNat i) (UInt32.ofNat r) (UInt32.ofNat d)) (UInt32.ofNat (encB 7 pastB)) (UInt32.ofNat (encB 7 pastC)) (UInt32.ofNat (encB 7 pastD)) (UInt32.ofNat (encB 7 last)) n (UInt32.ofNat fuel) (packSt (UInt32.ofNat i + 1) 0 1 n (UInt32.ofNat (b - (d + 6 * t))) du' D e)
                (packI32Pair (Int64.ofInt a - Int64.ofInt (vOf 6 t r d)) (-6)) 0 M'')
              (UInt8.ofNat ((UInt32.ofNat i + 1).toNat + 1)) 6
              (computeMask ctx (UInt32.ofNat i + 1) 0 1 0 (Int64.ofInt a - Int64.ofInt (vOf 6 t r d))
                (UInt32.ofNat (b - (d + 6 * t))) (-6)) (UInt32.ofNat du) D M') else M') M else M) M := by
          apply hite _ (Or.inr rfl)
          apply hite (Or.inl ByteArray.size_empty)
          apply hite (Or.inr rfl)
          exact loopU32_id 5040 _ (fun D M' hM' =>
            hite (walkJFast_id ctx _ (fun n e du' M'' hM'' => fuse_id ctx fuel (Seven.RingSlope.advance lim (UInt32.ofNat i) (UInt32.ofNat r) (UInt32.ofNat d)) (UInt32.ofNat (encB 7 pastB)) (UInt32.ofNat (encB 7 pastC)) (UInt32.ofNat (encB 7 pastD)) (UInt32.ofNat (encB 7 last)) n _ _ _ M'' (by omega) hM'') _ 6 _ _ D M' (by decide) hM') (Or.inr rfl))
            _ 0 M rfl (by omega)
        match kd with
        | 0 =>

          obtain ⟨hG, ⟨hR0, hperm, hdoor, hpw⟩, hk3, hxr, hwl, hnew, hwt', halong'⟩ := halong
          rw [Slope.go, dite_eq_left hf_pos]; dsimp only
          rw [ui, ut, ur, ud, ub, udu, uz, uq, hvc.hgate i r (encB 7 last) d (by omega) (by omega) hq_lt (by omega) hG,
            ite_eq_left rfl, hf_sub, ua, um, upm, upM, hwt_u, hy_u, vOfFast_eq ht (by omega) (by omega)]
          rcases hid_M1 with hM1z | hM1eq
          · rw [(ba_usize_eq_zero_iff (by omega)).mpr hM1z, ite_eq_left rfl]; exact hM1z
          rw [hM1eq]
          by_cases hMz : (M.usize == 0) = true
          · rw [ite_eq_left hMz]; exact (ba_usize_eq_zero_iff (by omega)).mp hMz
          rw [ite_eq_right hMz, hvc.hkd i hi, hm'_eq, hfBase_eq]
          have hnr_u : UInt32.ofNat r + 1 = UInt32.ofNat (r + 1) := by
            apply UInt32.toNat_inj.mp
            rw [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat', UInt32.toNat_one,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          have hk3f : k3OkFast ctx (UInt32.ofNat i) (UInt32.ofNat (kdF (qs.map Prod.fst) i))
              (UInt32.ofNat t) (UInt32.ofNat r) (UInt32.ofNat d) (Int64.ofInt a)
              (UInt32.ofNat b) (UInt32.ofNat (b - (d + 6 * t))) (Int64.ofInt (vOf 6 t r d)) = true := by
            apply k3OkFast_of_k3Ok hvc hnp hW hS hcaps hPR hi ht (by omega) (by omega) hb hwt (by omega) (by omega) (hkd_le_all i hi) ht_le
            unfold k3Ok at hk3
            by_cases hc0 : kdF (qs.map Prod.fst) i = 0
            · rw [ite_eq_left (by simp [hc0])] at hk3; rw [ite_eq_left hc0]
              simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hk3
              exact ⟨hk3.1, fun hcl => hk3.2.resolve_left (by simp [hcl])⟩
            · rw [ite_eq_right (by simp [hc0])] at hk3; rw [ite_eq_right hc0]
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hk3; exact hk3
          have hxrf := xrFast_of_xrF hvc hnp hW hS hcaps hPR habh hrp_lt hoi_lt hoi_ne (kind := 0) (by omega)
            hi ht (by omega) (by omega) hb hwt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (hkd_le_all i hi) (fun h0 => by have := ht_le h0; omega) (fun h => by cases h) hxr
          change xrFast ctx 0 _ _ _ _ _ _ _ _ _ = true at hxrf
          have hlive' := liveFast_of_along hvc hnp hW hS hcaps hPR hRun hi ht (by omega) (by omega) hb (by omega)
            (by omega) (by omega) (by unfold vOf; omega) (by unfold vOf; omega) (hkd_le_all i hi) ht_le halong'
          have hraw_bit := computeMask_bit_of_live (ctx := ctx) (i := i) (t := t) (r := r + 1) (d := d) (b := b)
            (j := R0.length) (a := Int64.ofInt a) (m := Int64.ofInt (max m (vOf 6 t r d)))
            ht (by omega) (by omega) (by omega) (by omega) hlive'
          have hkeep : (1:ℕ) ≠ 0 → R0.length ≠ 4 := by
            intro _ h4
            exact hclean.1 rfl (by simp [h4])
          have hmk_bit := Seven.Thin.keep (by omega) hkeep hraw_bit
          rw [show UInt32.ofNat 1 = (1 : UInt32) from rfl] at hmk_bit
          set mk := Seven.Thin.filter 1 (computeMask ctx (UInt32.ofNat i) (UInt32.ofNat t) (UInt32.ofNat (r + 1)) (UInt32.ofNat d)
            (Int64.ofInt a) (UInt32.ofNat b) (Int64.ofInt (max m (vOf 6 t r d))))
          have hmk_ne : ¬ (mk == 0) = true := by
            simp only [beq_iff_eq]; intro h0; rw [h0] at hmk_bit; simp at hmk_bit
          have hnpm_eq : (if Int64.ofInt pm < Int64.ofInt (potF R.pa R.pb R.ph 0 t r d) then Int64.ofInt pm else Int64.ofInt (potF R.pa R.pb R.ph 0 t r d)) =
              Int64.ofInt (min pm (potF R.pa R.pb R.ph 0 t r d)) := by
            by_cases hlt : pm < potF R.pa R.pb R.ph 0 t r d
            · rw [ite_eq_left (by rw [Int64.lt_iff_toInt_lt, int64_toInt_ofInt (by omega) (by omega), int64_toInt_ofInt (by omega) (by omega)]; exact hlt),
                min_eq_left (le_of_lt hlt)]
            · rw [ite_eq_right (by rw [Int64.lt_iff_toInt_lt, int64_toInt_ofInt (by omega) (by omega), int64_toInt_ofInt (by omega) (by omega)]; exact hlt),
                min_eq_right (by omega)]
          have hnpM_eq : (if Int64.ofInt pM > Int64.ofInt (potF R.pa R.pb R.ph 0 t r d) then Int64.ofInt pM else Int64.ofInt (potF R.pa R.pb R.ph 0 t r d)) =
              Int64.ofInt (max pM (potF R.pa R.pb R.ph 0 t r d)) := by
            by_cases hgt : potF R.pa R.pb R.ph 0 t r d < pM
            · rw [ite_eq_left (by rw [gt_iff_lt, Int64.lt_iff_toInt_lt, int64_toInt_ofInt (by omega) (by omega), int64_toInt_ofInt (by omega) (by omega)]; exact hgt),
                max_eq_left (le_of_lt hgt)]
            · rw [ite_eq_right (by rw [gt_iff_lt, Int64.lt_iff_toInt_lt, int64_toInt_ofInt (by omega) (by omega), int64_toInt_ofInt (by omega) (by omega)]; exact hgt),
                max_eq_right (by omega)]
          have hv := hperm v List.mem_cons_self
          obtain ⟨idx, hidx, hget⟩ := sdTab3_mem_idx hlast hv hwl
          have hstep_zero : (loopU32 6 0 (fun idx' M' =>
              let D := baGetU16 ctx.s3BA ((UInt32.ofNat (encB 7 last)).toUSize * 6 + idx'.toUSize)
              let emk := Ride.trim ctx prev (UInt32.ofNat i) (UInt32.ofNat (encB 7 last)) D (if ctx.js && baGetU16 ctx.ciBA D.toUSize == (if ctx.js then baGetU16 ctx.b2CiBA (UInt32.ofNat (encB 7 last)).toUSize else 9999)
                then mk &&& 1 else mk)
              if (D == (if UInt32.ofNat (kdF (qs.map Prod.fst) i) != 0 && 5 ≤ UInt32.ofNat r then baGetU16 ctx.nxtBA (UInt32.ofNat (encB 7 pastA)).toUSize else 9999) || emk == 0) = true then M'
              else walkJFast ctx (fun n e du' M'' =>
                Slope.go ctx (Seven.RingSlope.advance lim (UInt32.ofNat i) (UInt32.ofNat r) (UInt32.ofNat d)) (UInt32.ofNat (encB 7 pastB)) (UInt32.ofNat (encB 7 pastC)) (UInt32.ofNat (encB 7 pastD)) (UInt32.ofNat (encB 7 last)) n (UInt32.ofNat fuel) (packSt (UInt32.ofNat i) (UInt32.ofNat t) (UInt32.ofNat (r + 1)) (UInt32.ofNat d + n)
                  (UInt32.ofNat b) du' (UInt32.ofNat (encB 7 z)) e)
                  (packI32Pair (Int64.ofInt a) (Int64.ofInt (max m (vOf 6 t r d))))
                  (packI32Pair (Int64.ofInt (min pm (potF R.pa R.pb R.ph 0 t r d))) (Int64.ofInt (max pM (potF R.pa R.pb R.ph 0 t r d)))) M'')
                (UInt8.ofNat ((UInt32.ofNat i).toNat + 1)) 6 emk (UInt32.ofNat du) D M') M).size = 0 := by
            apply loopU32_complete 6 (by decide) _ (fun idx' M' hM' => by
              dsimp only
              exact hite (Or.inr rfl) (walkJFast_id ctx _ (fun n e du' M'' hM'' => fuse_id ctx fuel (Seven.RingSlope.advance lim (UInt32.ofNat i) (UInt32.ofNat r) (UInt32.ofNat d)) (UInt32.ofNat (encB 7 pastB)) (UInt32.ofNat (encB 7 pastC)) (UInt32.ofNat (encB 7 pastD)) (UInt32.ofNat (encB 7 last)) n _ _ _ M'' (by omega) hM'') _ 6 _ _ _ M' (by decide) hM'))
              idx hidx M (by omega)
            dsimp only
            have hidx_us : (UInt32.ofNat idx).toUSize = USize.ofNat idx := by
              apply USize.toNat_inj.mp; rw [UInt32.toNat_toUSize, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega), usize_ofNat_toNat (by omega)]
            have hD_eq : baGetU16 ctx.s3BA ((UInt32.ofNat (encB 7 last)).toUSize * 6 + (UInt32.ofNat idx).toUSize) =
                UInt32.ofNat (encB 7 v) := by
              rw [hidx_us, hvc.hs3BA hlast hidx, hget]
            rw [hD_eq]
            have raw_bit : ((if ctx.js && baGetU16 ctx.ciBA (UInt32.ofNat (encB 7 v)).toUSize ==
                (if ctx.js then baGetU16 ctx.b2CiBA (UInt32.ofNat (encB 7 last)).toUSize else 9999)
                then mk &&& 1 else mk).toNat >>> R0.length) % 2 = 1 := by
              by_cases hj : (ctx.js && baGetU16 ctx.ciBA (UInt32.ofNat (encB 7 v)).toUSize ==
                  (if ctx.js then baGetU16 ctx.b2CiBA (UInt32.ofNat (encB 7 last)).toUSize else 9999)) = true
              · rw [ite_eq_left hj]
                simp only [Bool.and_eq_true, beq_iff_eq, hvc.hjs] at hj
                have hjs_true : js = true := hj.1
                rw [hjs_true, ite_eq_left rfl, hvc.hciBA hv, hvc.hb2CiBA hlast] at hj
                have hci_eq : (ciTab 7 (permCodes 7 7))[encB 7 v]! =
                    (ciTab 7 (permCodes 7 7))[(nxtTab 7 (permCodes 7 7))[encB 7 last]!]! := by
                  have := congrArg UInt32.toNat hj.2
                  rw [UInt32.toNat_ofNat', UInt32.toNat_ofNat',
                    Nat.mod_eq_of_lt (by have := ciTab_lt (encB_lt hv); omega),
                    Nat.mod_eq_of_lt (by have := ciTab_lt (nxtTab_lt (encB_lt hlast)); omega)] at this
                  exact this
                rw [hEnc.nxt_eq last (K16.tau2 7 last) hlast rfl] at hci_eq
                have hrot : v ~r K16.tau2 7 last := hEnc.ci_inj v (K16.tau2 7 last) hv (K16.permW_tau2 (by omega) hlast) hci_eq
                have hR0nil : R0 = [] := (hjsA hjs_true).1 hrot
                subst hR0nil
                simp only [List.length_nil, Nat.shiftRight_zero, UInt32.toNat_and, UInt32.toNat_one, Nat.and_one_is_mod] at hmk_bit ⊢
                omega
              · rw [ite_eq_right hj]; exact hmk_bit
            have hemk_bit := Ride.keep hvc hi hlast hv hslide raw_bit (by omega)
            have hemk_ne : ¬ (Ride.trim ctx prev (UInt32.ofNat i) (UInt32.ofNat (encB 7 last)) (UInt32.ofNat (encB 7 v)) (if ctx.js && baGetU16 ctx.ciBA (UInt32.ofNat (encB 7 v)).toUSize ==
                (if ctx.js then baGetU16 ctx.b2CiBA (UInt32.ofNat (encB 7 last)).toUSize else 9999)
                then mk &&& 1 else mk) == 0) = true := by
              simp only [beq_iff_eq]; intro h0; rw [h0] at hemk_bit; simp at hemk_bit
            rw [ite_eq_right (Seven.Splice.keep htrail hv (by decide) (by omega) (fun ha => Ride.step hvc ha) hemk_ne)]
            have hpm_eq : UInt8.ofNat ((UInt32.ofNat i).toNat + 1) = UInt8.ofNat (i + 1) := by
              rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
            rw [hpm_eq]
            apply walkJFast_complete hvc hbm_lt _ (fun n e du' M'' hM'' => fuse_id ctx fuel (Seven.RingSlope.advance lim (UInt32.ofNat i) (UInt32.ofNat r) (UInt32.ofNat d)) (UInt32.ofNat (encB 7 pastB)) (UInt32.ofNat (encB 7 pastC)) (UInt32.ofNat (encB 7 pastD)) (UInt32.ofNat (encB 7 last)) n _ _ _ M'' (by omega) hM'')
              (UInt8.ofNat (i + 1)) (i + 1) (le_of_eq (J15.toNat_ofNat8 (by omega)))
              R0 6 _ du v M usedA usedC (blocksR rest') (by decide) (by omega) hemk_bit (by omega)
              hperm hdoor hMsz hM hC hB husedA husedC hnew hpw hbud
            intro M' du' hM'sz hdu' hM' hC' hB' hbud'
            have hd_add : UInt32.ofNat d + UInt32.ofNat (6 - 1 - R0.length) = UInt32.ofNat (d + (5 - R0.length)) := by
              apply UInt32.toNat_inj.mp
              rw [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat', UInt32.toNat_ofNat',
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            rw [hd_add]
            exact ih fuel (Seven.RingSlope.advance lim (UInt32.ofNat i) (UInt32.ofNat r) (UInt32.ofNat d)) pastB pastC pastD last (UInt32.ofNat (6 - 1 - R0.length)) i t (r + 1) (d + (5 - R0.length)) b du' a (max m (vOf 6 t r d))
              (min pm (potF R.pa R.pb R.ph 0 t r d)) (max pM (potF R.pa R.pb R.ph 0 t r d))
              z ((v :: R0).getLast (List.cons_ne_nil v R0)) (usedA ++ v :: R0) (usedC ++ v :: R0) M'
              (by omega) hi ht hr.2 (by omega) hb (by omega) hdu' ht_le
              ha1 ha2 (by unfold vOf; omega) (by unfold vOf; omega)
              (by omega) (by omega) (by omega) (by omega)
              (hperm _ (List.getLast_mem _)) hz
              (fun u hu => by rcases List.mem_append.mp hu with h | h; exact husedA u h; exact hperm u h)
              (fun u hu => by rcases List.mem_append.mp hu with h | h; exact husedC u h; exact hperm u h)
              hM'sz hM' hC' hB' hbud' (fun hj => (hjsA hj).2) hclean.2 (MeritJ16.Ride.advance hslide) htrail.2 (hseed.step (by decide) (by omega) (by omega)) halong'
          rw [hk3f, hxrf, ite_eq_left (show (true && true) = true from rfl), hnr_u, ite_eq_right hmk_ne, hnpm_eq, hnpM_eq,
            ite_eq_left ((ba_usize_eq_zero_iff (by omega)).mpr hstep_zero)]
          exact hstep_zero
        | 1 =>

          obtain ⟨hG, ⟨hR0, hperm, hdoor, hpw⟩, hk4, hxr, hwl, hnew, hwt', halong'⟩ := halong
          rw [Slope.go, dite_eq_left hf_pos]; dsimp only
          rw [ui, ut, ur, ud, ub, udu, uz, uq, hvc.hgate i r (encB 7 last) d (by omega) (by omega) hq_lt (by omega) hG,
            ite_eq_left rfl, hf_sub, ua, um, upm, upM, hwt_u, hy_u, vOfFast_eq ht (by omega) (by omega)]
          rcases hid_M1 with hM1z | hM1eq
          · rw [(ba_usize_eq_zero_iff (by omega)).mpr hM1z, ite_eq_left rfl]; exact hM1z
          rw [hM1eq]
          by_cases hMz : (M.usize == 0) = true
          · rw [ite_eq_left hMz]; exact (ba_usize_eq_zero_iff (by omega)).mp hMz
          rw [ite_eq_right hMz, hvc.hkd i hi, hm'_eq, hfBase_eq]
          have hid_M2 : Id1 (if (k3OkFast ctx (UInt32.ofNat i) (UInt32.ofNat (kdF (qs.map Prod.fst) i)) (UInt32.ofNat t)
                (UInt32.ofNat r) (UInt32.ofNat d) (Int64.ofInt a) (UInt32.ofNat b) (UInt32.ofNat (b - (d + 6 * t))) (Int64.ofInt (vOf 6 t r d)) &&
                xrFast ctx 0 (UInt32.ofNat i) (UInt32.ofNat (kdF (qs.map Prod.fst) i)) (UInt32.ofNat t) (UInt32.ofNat r) (UInt32.ofNat d)
                  (Int64.ofInt a) (UInt32.ofNat b) (Int64.ofInt pm) (Int64.ofInt pM)) = true then
              if (Seven.Thin.filter 1 (computeMask ctx (UInt32.ofNat i) (UInt32.ofNat t) (UInt32.ofNat r + 1) (UInt32.ofNat d) (Int64.ofInt a) (UInt32.ofNat b)
                (Int64.ofInt (max m (vOf 6 t r d)))) == 0) = true then M
              else loopU32 6 0 (fun idx' M' =>
                let D := baGetU16 ctx.s3BA ((UInt32.ofNat (encB 7 last)).toUSize * 6 + idx'.toUSize)
                let emk := Ride.trim ctx prev (UInt32.ofNat i) (UInt32.ofNat (encB 7 last)) D (if (ctx.js && baGetU16 ctx.ciBA D.toUSize == (if ctx.js = true then baGetU16 ctx.b2CiBA (UInt32.ofNat (encB 7 last)).toUSize else 9999)) = true
                  then Seven.Thin.filter 1 (computeMask ctx (UInt32.ofNat i) (UInt32.ofNat t) (UInt32.ofNat r + 1) (UInt32.ofNat d) (Int64.ofInt a) (UInt32.ofNat b) (Int64.ofInt (max m (vOf 6 t r d)))) &&& 1
                  else Seven.Thin.filter 1 (computeMask ctx (UInt32.ofNat i) (UInt32.ofNat t) (UInt32.ofNat r + 1) (UInt32.ofNat d) (Int64.ofInt a) (UInt32.ofNat b) (Int64.ofInt (max m (vOf 6 t r d)))))
                if (D == (if UInt32.ofNat (kdF (qs.map Prod.fst) i) != 0 && 5 ≤ UInt32.ofNat r then baGetU16 ctx.nxtBA (UInt32.ofNat (encB 7 pastA)).toUSize else 9999) || emk == 0) = true then M'
                else walkJFast ctx (fun n e du' M'' =>
                  Slope.go ctx (Seven.RingSlope.advance lim (UInt32.ofNat i) (UInt32.ofNat r) (UInt32.ofNat d)) (UInt32.ofNat (encB 7 pastB)) (UInt32.ofNat (encB 7 pastC)) (UInt32.ofNat (encB 7 pastD)) (UInt32.ofNat (encB 7 last)) n (UInt32.ofNat fuel) (packSt (UInt32.ofNat i) (UInt32.ofNat t) (UInt32.ofNat r + 1) (UInt32.ofNat d + n)
                    (UInt32.ofNat b) du' (UInt32.ofNat (encB 7 z)) e)
                    (packI32Pair (Int64.ofInt a) (Int64.ofInt (max m (vOf 6 t r d))))
                    (packI32Pair (if Int64.ofInt pm < Int64.ofInt (potF R.pa R.pb R.ph 0 t r d) then Int64.ofInt pm else Int64.ofInt (potF R.pa R.pb R.ph 0 t r d))
                      (if Int64.ofInt pM > Int64.ofInt (potF R.pa R.pb R.ph 0 t r d) then Int64.ofInt pM else Int64.ofInt (potF R.pa R.pb R.ph 0 t r d))) M'')
                  (UInt8.ofNat ((UInt32.ofNat i).toNat + 1)) 6 emk (UInt32.ofNat du) D M') M else M) M := by
            apply hite _ (Or.inr rfl)
            apply hite (Or.inr rfl)
            exact loopU32_id 6 _ (fun idx' M' hM' => by
              dsimp only
              exact hite (Or.inr rfl) (walkJFast_id ctx _ (fun n e du' M'' hM'' => fuse_id ctx fuel (Seven.RingSlope.advance lim (UInt32.ofNat i) (UInt32.ofNat r) (UInt32.ofNat d)) (UInt32.ofNat (encB 7 pastB)) (UInt32.ofNat (encB 7 pastC)) (UInt32.ofNat (encB 7 pastD)) (UInt32.ofNat (encB 7 last)) n _ _ _ M'' (by omega) hM'') _ 6 _ _ _ M' (by decide) hM'))
              _ 0 M rfl (by omega)
          rcases hid_M2 with hM2z | hM2eq
          · rw [(ba_usize_eq_zero_iff (by omega)).mpr hM2z, ite_eq_left rfl]; exact hM2z
          rw [hM2eq, ite_eq_right hMz]
          unfold k4Ok at hk4; simp only [Bool.and_eq_true, decide_eq_true_eq] at hk4
          have hk4f := k4OkFast_of_k4Ok hvc hnp hW hS hcaps hPR hi ht (by omega) (by omega) hb hwt (by omega) (by omega)
            (hkd_le_all i hi) ⟨hk4.1.1.1, hk4.1.1.2, hk4.1.2, hk4.2⟩
          have hxrf := xrFast_of_xrF hvc hnp hW hS hcaps hPR habh hrp_lt hoi_lt hoi_ne (kind := 1) (by omega)
            hi ht (by omega) (by omega) hb hwt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (hkd_le_all i hi) (fun _ => hk4.1.1.1) (fun _ => hk4.1.2) hxr
          change xrFast ctx 1 _ _ _ _ _ _ _ _ _ = true at hxrf
          have ht1_lt : t + 1 < 16 := by have := hkd_le_all i hi; omega
          have hnt_u : UInt32.ofNat t + 1 = UInt32.ofNat (t + 1) := by
            apply UInt32.toNat_inj.mp
            rw [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat', UInt32.toNat_one,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          have hnr_u : UInt32.ofNat r + 1 = UInt32.ofNat (r + 1) := by
            apply UInt32.toNat_inj.mp
            rw [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat', UInt32.toNat_one,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          have hlive' := liveFast_of_along hvc hnp hW hS hcaps hPR hRun hi ht1_lt (by omega) (by omega) hb (by omega)
            (by omega) (by omega) (by unfold vOf; omega) (by unfold vOf; omega) (hkd_le_all i hi) (fun _ => hk4.1.1.1) halong'
          have hmk_bit := computeMask_bit_of_live (ctx := ctx) (i := i) (t := t + 1) (r := r + 1) (d := d) (b := b)
            (j := R0.length) (a := Int64.ofInt a) (m := Int64.ofInt (max m (vOf 6 t r d)))
            ht1_lt (by omega) (by omega) (by omega) (by omega) hlive'
          set mk := computeMask ctx (UInt32.ofNat i) (UInt32.ofNat (t + 1)) (UInt32.ofNat (r + 1)) (UInt32.ofNat d)
            (Int64.ofInt a) (UInt32.ofNat b) (Int64.ofInt (max m (vOf 6 t r d)))
          have hmk_ne : ¬ (mk == 0) = true := by
            simp only [beq_iff_eq]; intro h0; rw [h0] at hmk_bit; simp at hmk_bit
          have hfp_eq : Int64.ofInt (potF R.pa R.pb R.ph 0 t r d) - ctx.ph = Int64.ofInt (potF R.pa R.pb R.ph 1 t r d) := by
            rw [hvc.hph, int64_ofInt_sub (by omega) (by omega) (by omega) (by omega)]
            congr 1; unfold potF; push_cast; ring
          have hfp_bd : -200200 ≤ potF R.pa R.pb R.ph 1 t r d ∧ potF R.pa R.pb R.ph 1 t r d ≤ 200200 := by
            have : potF R.pa R.pb R.ph 1 t r d = potF R.pa R.pb R.ph 0 t r d - R.ph := by unfold potF; push_cast; ring
            omega
          have hnpm_eq : (if Int64.ofInt pm < Int64.ofInt (potF R.pa R.pb R.ph 1 t r d) then Int64.ofInt pm else Int64.ofInt (potF R.pa R.pb R.ph 1 t r d)) =
              Int64.ofInt (min pm (potF R.pa R.pb R.ph 1 t r d)) := by
            by_cases hlt : pm < potF R.pa R.pb R.ph 1 t r d
            · rw [ite_eq_left (by rw [Int64.lt_iff_toInt_lt, int64_toInt_ofInt (by omega) (by omega), int64_toInt_ofInt (by omega) (by omega)]; exact hlt),
                min_eq_left (le_of_lt hlt)]
            · rw [ite_eq_right (by rw [Int64.lt_iff_toInt_lt, int64_toInt_ofInt (by omega) (by omega), int64_toInt_ofInt (by omega) (by omega)]; exact hlt),
                min_eq_right (by omega)]
          have hnpM_eq : (if Int64.ofInt pM > Int64.ofInt (potF R.pa R.pb R.ph 1 t r d) then Int64.ofInt pM else Int64.ofInt (potF R.pa R.pb R.ph 1 t r d)) =
              Int64.ofInt (max pM (potF R.pa R.pb R.ph 1 t r d)) := by
            by_cases hgt : potF R.pa R.pb R.ph 1 t r d < pM
            · rw [ite_eq_left (by rw [gt_iff_lt, Int64.lt_iff_toInt_lt, int64_toInt_ofInt (by omega) (by omega), int64_toInt_ofInt (by omega) (by omega)]; exact hgt),
                max_eq_left (le_of_lt hgt)]
            · rw [ite_eq_right (by rw [gt_iff_lt, Int64.lt_iff_toInt_lt, int64_toInt_ofInt (by omega) (by omega), int64_toInt_ofInt (by omega) (by omega)]; exact hgt),
                max_eq_right (by omega)]
          have hv := hperm v List.mem_cons_self
          obtain ⟨idx, hidx, hget⟩ := sdTab4_mem_idx hlast hv hwl
          rw [hk4f, hxrf, ite_eq_left (show (true && true) = true from rfl), hnt_u, hnr_u, ite_eq_right hmk_ne, hfp_eq, hnpm_eq, hnpM_eq]
          apply loopU32_complete 24 (by decide) _ (fun idx' M' hM' =>
            hite (Or.inr rfl) (walkJFast_id ctx _ (fun n e du' M'' hM'' => fuse_id ctx fuel (Seven.RingSlope.advance lim (UInt32.ofNat i) (UInt32.ofNat r) (UInt32.ofNat d)) (UInt32.ofNat (encB 7 pastB)) (UInt32.ofNat (encB 7 pastC)) (UInt32.ofNat (encB 7 pastD)) (UInt32.ofNat (encB 7 last)) n _ _ _ M'' (by omega) hM'') _ 6 _ _ _ M' (by decide) hM'))
            idx hidx M (by omega)
          have hidx_us : (UInt32.ofNat idx).toUSize = USize.ofNat idx := by
            apply USize.toNat_inj.mp; rw [UInt32.toNat_toUSize, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega), usize_ofNat_toNat (by omega)]
          have hD_eq : baGetU16 ctx.s4BA ((UInt32.ofNat (encB 7 last)).toUSize * 24 + (UInt32.ofNat idx).toUSize) =
              UInt32.ofNat (encB 7 v) := by
            rw [hidx_us, hvc.hs4BA hlast hidx, hget]
          rw [hD_eq]
          have hemk_bit : ((if ctx.js && baGetU16 ctx.ciBA (UInt32.ofNat (encB 7 v)).toUSize ==
              (if ctx.js then baGetU16 ctx.b2CiBA (UInt32.ofNat (encB 7 last)).toUSize else 9999)
              then mk &&& 1 else mk).toNat >>> R0.length) % 2 = 1 := by
            by_cases hj : (ctx.js && baGetU16 ctx.ciBA (UInt32.ofNat (encB 7 v)).toUSize ==
                (if ctx.js then baGetU16 ctx.b2CiBA (UInt32.ofNat (encB 7 last)).toUSize else 9999)) = true
            · rw [ite_eq_left hj]
              simp only [Bool.and_eq_true, beq_iff_eq, hvc.hjs] at hj
              have hjs_true : js = true := hj.1
              rw [hjs_true, ite_eq_left rfl, hvc.hciBA hv, hvc.hb2CiBA hlast] at hj
              have hci_eq : (ciTab 7 (permCodes 7 7))[encB 7 v]! =
                  (ciTab 7 (permCodes 7 7))[(nxtTab 7 (permCodes 7 7))[encB 7 last]!]! := by
                have := congrArg UInt32.toNat hj.2
                rw [UInt32.toNat_ofNat', UInt32.toNat_ofNat',
                  Nat.mod_eq_of_lt (by have := ciTab_lt (encB_lt hv); omega),
                  Nat.mod_eq_of_lt (by have := ciTab_lt (nxtTab_lt (encB_lt hlast)); omega)] at this
                exact this
              rw [hEnc.nxt_eq last (K16.tau2 7 last) hlast rfl] at hci_eq
              have hrot : v ~r K16.tau2 7 last := hEnc.ci_inj v (K16.tau2 7 last) hv (K16.permW_tau2 (by omega) hlast) hci_eq
              have hR0nil : R0 = [] := (hjsA hjs_true).1 hrot
              subst hR0nil
              simp only [List.length_nil, Nat.shiftRight_zero, UInt32.toNat_and, UInt32.toNat_one, Nat.and_one_is_mod] at hmk_bit ⊢
              omega
            · rw [ite_eq_right hj]; exact hmk_bit
          have hemk_ne : ¬ ((if ctx.js && baGetU16 ctx.ciBA (UInt32.ofNat (encB 7 v)).toUSize ==
              (if ctx.js then baGetU16 ctx.b2CiBA (UInt32.ofNat (encB 7 last)).toUSize else 9999)
              then mk &&& 1 else mk) == 0) = true := by
            simp only [beq_iff_eq]; intro h0; rw [h0] at hemk_bit; simp at hemk_bit
          rw [ite_eq_right (Seven.Splice.keep htrail hv (by decide) (by omega) (fun ha => Ride.step hvc ha) hemk_ne)]
          have hpm_eq : UInt8.ofNat ((UInt32.ofNat i).toNat + 1) = UInt8.ofNat (i + 1) := by
            rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          rw [hpm_eq]
          apply walkJFast_complete hvc hbm_lt _ (fun n e du' M'' hM'' => fuse_id ctx fuel (Seven.RingSlope.advance lim (UInt32.ofNat i) (UInt32.ofNat r) (UInt32.ofNat d)) (UInt32.ofNat (encB 7 pastB)) (UInt32.ofNat (encB 7 pastC)) (UInt32.ofNat (encB 7 pastD)) (UInt32.ofNat (encB 7 last)) n _ _ _ M'' (by omega) hM'')
            (UInt8.ofNat (i + 1)) (i + 1) (le_of_eq (J15.toNat_ofNat8 (by omega)))
            R0 6 _ du v M usedA usedC (blocksR rest') (by decide) (by omega) hemk_bit (by omega)
            hperm hdoor hMsz hM hC hB husedA husedC hnew hpw hbud
          intro M' du' hM'sz hdu' hM' hC' hB' hbud'
          have hd_add : UInt32.ofNat d + UInt32.ofNat (6 - 1 - R0.length) = UInt32.ofNat (d + (5 - R0.length)) := by
            apply UInt32.toNat_inj.mp
            rw [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat', UInt32.toNat_ofNat',
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          rw [hd_add]
          exact ih fuel (Seven.RingSlope.advance lim (UInt32.ofNat i) (UInt32.ofNat r) (UInt32.ofNat d)) pastB pastC pastD last (UInt32.ofNat (6 - 1 - R0.length)) i (t + 1) (r + 1) (d + (5 - R0.length)) b du' a (max m (vOf 6 t r d))
            (min pm (potF R.pa R.pb R.ph 1 t r d)) (max pM (potF R.pa R.pb R.ph 1 t r d))
            z ((v :: R0).getLast (List.cons_ne_nil v R0)) (usedA ++ v :: R0) (usedC ++ v :: R0) M'
            (by omega) hi ht1_lt hr.2 (by omega) hb (by omega) hdu'
            (fun _ => hk4.1.1.1)
            ha1 ha2 (by unfold vOf; omega) (by unfold vOf; omega)
            (by omega) (by omega) (by omega) (by omega)
            (hperm _ (List.getLast_mem _)) hz
            (fun u hu => by rcases List.mem_append.mp hu with h | h; exact husedA u h; exact hperm u h)
            (fun u hu => by rcases List.mem_append.mp hu with h | h; exact husedC u h; exact hperm u h)
            hM'sz hM' hC' hB' hbud' (fun hj => (hjsA hj).2) hclean.2 (MeritJ16.Ride.advance hslide) htrail.2 (hseed.step (by decide) (by omega) (by omega)) halong'
        | _ + 2 =>

          obtain ⟨hG, ⟨hR0, hperm, hdoor, hpw⟩, hfin, hne_np, hbest, hxc, hE, hwt', halong'⟩ := halong
          rw [decide_eq_true_eq] at hbest
          have hi1_lt : i + 1 < qs.length := by omega
          have hi1_u : UInt32.ofNat i + 1 = UInt32.ofNat (i + 1) := by
            apply UInt32.toNat_inj.mp
            rw [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat', UInt32.toNat_one,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          have hi1_ne : ¬ (UInt32.ofNat (i + 1) == ctx.np) = true := by
            rw [hvc.hnp, beq_iff_eq]; intro h; have := congrArg UInt32.toNat h
            rw [UInt32.toNat_ofNat', UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
            exact hne_np this
          have hearly := hvc.hearly i r (encB 7 last) d (by omega) (by omega) hq_lt (by omega) hE
          have hcomp := compOkFast_of_compOk hvc hnp hW hcaps hPR (y := b - (d + 6 * t)) (a := a) (v := vOf 6 t r d) hi (by omega) (by omega) (by omega)
            (by unfold vOf; omega) (by unfold vOf; omega) (by rw [ite_eq_right hne_np]; exact ⟨hbest, hearly⟩)
          have hshape : (if (UInt32.ofNat (kdF (qs.map Prod.fst) i) == 0) = true then
              decide (2 ≤ UInt32.ofNat r) && decide (getLo ctx (UInt32.ofNat i) ≤ UInt32.ofNat d) &&
              decide (UInt32.ofNat d ≤ getHi ctx (UInt32.ofNat i)) &&
              s3Contains ctx (UInt32.ofNat (encB 7 last)) (UInt32.ofNat (encB 7 z))
            else decide (Int64.ofInt m < Int64.ofInt (vOf 6 t r d))) = true := by
            unfold FinOk at hfin
            by_cases hc0 : kdF (qs.map Prod.fst) i = 0
            · rw [ite_eq_left (by simp [hc0])]; rw [ite_eq_left hc0] at hfin
              obtain ⟨hr2, hlo, hhi, hcl⟩ := hfin
              rw [hvc.hlo i hi, hvc.hhi i hi, s3Contains_true hvc hlast hz hcl]
              simp only [Bool.and_eq_true, decide_eq_true_eq, and_true]
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · change (2 : UInt32).toNat ≤ (UInt32.ofNat r).toNat
                rw [show (2 : UInt32).toNat = 2 from rfl, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hr2
              · change (UInt32.ofNat (loF (qs.map Prod.fst) i)).toNat ≤ (UInt32.ofNat d).toNat
                rw [UInt32.toNat_ofNat', UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hlo
              · change (UInt32.ofNat d).toNat ≤ (UInt32.ofNat (hiF (qs.map Prod.fst) i)).toNat
                have hhi_lt : hiF (qs.map Prod.fst) i < 2 ^ 32 := by have := (hspecs_lt i hi).2; omega
                rw [UInt32.toNat_ofNat', UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hhi_lt]; exact hhi
            · have hcne : ¬ (UInt32.ofNat (kdF (qs.map Prod.fst) i) == 0) = true := by
                simp only [beq_iff_eq]; intro h; have := congrArg UInt32.toNat h
                rw [UInt32.toNat_ofNat', UInt32.toNat_zero, Nat.mod_eq_of_lt (by have := hkd_le_all i hi; omega)] at this; exact hc0 this
              rw [ite_eq_right hcne]; rw [ite_eq_right hc0] at hfin
              rw [decide_eq_true_eq, Int64.lt_iff_toInt_lt, int64_toInt_ofInt (by omega) (by omega),
                int64_toInt_ofInt (by omega) (by omega)]
              exact hfin
          have hxcf := xcFast_of_xcF hvc hnp hW hS hcaps hPR habh hrp_lt hoi_lt hvlo_bd hvhi_bd
            hi ht (by omega) (by omega) hb hwt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (hkd_le_all i hi) hxc
          have hna_eq : Int64.ofInt a - Int64.ofInt (vOf 6 t r d) = Int64.ofInt (a - vOf 6 t r d) :=
            int64_ofInt_sub (by omega) (by omega) (by omega) (by omega)
          have hlive' := liveFast_of_along hvc hnp hW hS hcaps hPR hRun hi1_lt (by omega) (by omega) (by omega)
            (by omega) (by omega) (by unfold vOf; omega) (by unfold vOf; omega) (by omega) (by omega)
            (hkd_le_all (i + 1) hi1_lt) (fun h0 => Nat.pos_of_ne_zero h0) halong'
          have hmk_bit := computeMask_bit_of_live (ctx := ctx) (i := i + 1) (t := 0) (r := 1) (d := 0)
            (b := b - (d + 6 * t)) (j := R0.length) (a := Int64.ofInt (a - vOf 6 t r d)) (m := (-6 : Int64))
            (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa using hlive')
          set mk := computeMask ctx (UInt32.ofNat (i + 1)) 0 1 0 (Int64.ofInt (a - vOf 6 t r d))
            (UInt32.ofNat (b - (d + 6 * t))) (-6)
          have hmk_ne : ¬ (mk == 0) = true := by
            simp only [beq_iff_eq]; intro h0
            change (mk.toNat >>> R0.length) % 2 = 1 at hmk_bit
            rw [h0] at hmk_bit; simp at hmk_bit
          have hv := hperm v List.mem_cons_self
          have hv_lt : encB 7 v < 5040 := lt_of_lt_of_le (encB_lt hv) hsz_le
          have hpm_eq : UInt8.ofNat ((UInt32.ofNat (i + 1)).toNat + 1) = UInt8.ofNat (i + 2) := by
            rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          have hstep_zero : (loopU32 5040 0 (fun D M' =>
              if Seven.RingSlope.accept lim (UInt32.ofNat i).toNat (UInt32.ofNat r).toNat (UInt32.ofNat d).toNat then (walkJFast ctx (fun n e du' M'' =>
                Slope.go ctx (Seven.RingSlope.advance lim (UInt32.ofNat i) (UInt32.ofNat r) (UInt32.ofNat d)) (UInt32.ofNat (encB 7 pastB)) (UInt32.ofNat (encB 7 pastC)) (UInt32.ofNat (encB 7 pastD)) (UInt32.ofNat (encB 7 last)) n (UInt32.ofNat fuel) (packSt (UInt32.ofNat (i + 1)) 0 1 n (UInt32.ofNat (b - (d + 6 * t))) du' D e)
                  (packI32Pair (Int64.ofInt (a - vOf 6 t r d)) (-6)) 0 M'')
                (UInt8.ofNat (i + 2)) 6 mk (UInt32.ofNat du) D M') else M') M).size = 0 := by
            apply loopU32_complete 5040 (by decide) _ (fun D M' hM' =>
              hite (walkJFast_id ctx _ (fun n e du' M'' hM'' => fuse_id ctx fuel (Seven.RingSlope.advance lim (UInt32.ofNat i) (UInt32.ofNat r) (UInt32.ofNat d)) (UInt32.ofNat (encB 7 pastB)) (UInt32.ofNat (encB 7 pastC)) (UInt32.ofNat (encB 7 pastD)) (UInt32.ofNat (encB 7 last)) n _ _ _ M'' (by omega) hM'') _ 6 _ _ D M' (by decide) hM') (Or.inr rfl))
              (encB 7 v) hv_lt M (by omega)
            rw [ite_eq_left (Seven.RingSlope.jump32 hseed (by omega) (by omega) (by omega))]
            have hC_new : MC (encB 7) (fun j => (ciTab 7 (permCodes 7 7))[j]!) M (UInt8.ofNat (i + 2)) [] :=
              J15.mc_of_mb hB (by omega)
            apply walkJFast_complete hvc hbm_lt _ (fun n e du' M'' hM'' => fuse_id ctx fuel (Seven.RingSlope.advance lim (UInt32.ofNat i) (UInt32.ofNat r) (UInt32.ofNat d)) (UInt32.ofNat (encB 7 pastB)) (UInt32.ofNat (encB 7 pastC)) (UInt32.ofNat (encB 7 pastD)) (UInt32.ofNat (encB 7 last)) n _ _ _ M'' (by omega) hM'')
              (UInt8.ofNat (i + 2)) (i + 2) (le_of_eq (J15.toNat_ofNat8 (by omega)))
              R0 6 mk du v M usedA [] (blocksR rest') (by decide) (by omega) hmk_bit (by omega)
              hperm hdoor hMsz hM hC_new (fun j => le_trans (hB j) (by omega)) husedA (by simp) (by simp) hpw hbud
            intro M' du' hM'sz hdu' hM' hC' hB' hbud'
            have h0_pair : (0 : UInt64) = packI32Pair (Int64.ofInt 0) (Int64.ofInt 0) := by decide
            rw [h0_pair]
            exact ih fuel (Seven.RingSlope.advance lim (UInt32.ofNat i) (UInt32.ofNat r) (UInt32.ofNat d)) pastB pastC pastD last (UInt32.ofNat (6 - 1 - R0.length)) (i + 1) 0 1 (5 - R0.length) (b - (d + 6 * t)) du'
              (a - vOf 6 t r d) (-6) 0 0 v ((v :: R0).getLast (List.cons_ne_nil v R0))
              (usedA ++ v :: R0) (v :: R0) M'
              (by omega) hi1_lt (by omega) hr.2 (by omega) (by omega) (by omega) hdu'
              (fun h0 => Nat.pos_of_ne_zero h0)
              (by unfold vOf; omega) (by unfold vOf; omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (hperm _ (List.getLast_mem _)) hv
              (fun u hu => by rcases List.mem_append.mp hu with h | h; exact husedA u h; exact hperm u h)
              hperm hM'sz hM' (by exact hC') hB' hbud' hjsA hclean.2 (MeritJ16.Ride.advance hslide) htrail.2 Seven.RingSlope.Allowed.later halong'
          rw [Slope.go, dite_eq_left hf_pos]; dsimp only
          rw [ui, ut, ur, ud, ub, udu, uz, uq, hvc.hgate i r (encB 7 last) d (by omega) (by omega) hq_lt (by omega) hG,
            ite_eq_left rfl, hf_sub, ua, um, upm, upM, hvc.hkd i hi, hwt_u, hy_u, vOfFast_eq ht (by omega) (by omega),
            hcomp, hshape, hxcf, ite_eq_left (show (true && true && true) = true from rfl), hi1_u, ite_eq_right hi1_ne, hna_eq, ite_eq_right hmk_ne, hpm_eq,
            ite_eq_left ((ba_usize_eq_zero_iff (by omega)).mpr hstep_zero)]
          exact hstep_zero

private theorem par_false_j {part : ℕ → Bool} {pa pb : ℕ} (h : par part pa pb = false) :
    ∀ tp, pa ≤ tp → tp < pb → part tp = false := by
  intro tp h1 h2
  unfold par at h
  rw [List.any_map, List.any_eq_false] at h
  have h3 := h (tp - pa) (List.mem_range.mpr (by omega))
  have e : pa + (tp - pa) = tp := by omega
  simpa [Task.spawn, e] using h3

set_option maxHeartbeats 800000 in
/-- **Soundness of any mixture of baseline, transfer and splice gates.** -/
theorem fuse_jv {caps : List (List ℕ)} {PRl : List ℕ} {qs : List Q}
    {R : Rules} {V W bm fuel sm : ℕ} {gs : List (ℕ × ℕ × ℕ)} {js : Bool}
    (normal : Seven.RingSlope.Normal qs R.rp R.pa R.pb R.ph R.oi (V : ℤ) W bm)
    (fence : Seven.Rim.Fence qs (V : ℤ) W bm)
    (hne : qs ≠ []) (hnp : qs.length ≤ 10) (hV : V ≤ 500) (hW : W ≤ 200) (hbm : bm < 16)
    (hfuel : fuel < 2 ^ 31)
    (hcaps : ∀ row ∈ caps, ∀ v ∈ row, v ≤ 200) (hPR : ∀ v ∈ PRl, v ≤ 200)
    (hspecs : ∀ q ∈ qs, q.1.1 < 16 ∧ q.1.2.1 < 256 ∧ q.1.2.2 < 256)
    (hS : maxLeN (kdF (qs.map Prod.fst)) qs.length ≤ 14)
    (hsm : sm = maxLeN (kdF (qs.map Prod.fst)) qs.length)
    (hsm_le : ∀ q ∈ qs, q.1.1 ≤ sm + 1)
    (hc : J16.CapsOKV 7 (capF caps) (fun x => PRl.getD x 0) W sm qs)
    (hR : ∀ i < qs.length, vloF R i = (qs.getD i dq).2.1 ∧ vhiF R i = (qs.getD i dq).2.2)
    (hpa : 0 < R.pa) (hab : R.pa ≤ R.pb) (hXL : 2 * R.ph ≤ 6 * (R.pb - R.pa) + 5 * R.pa)
    (habh : R.pa ≤ 100 ∧ R.pb ≤ 100 ∧ R.ph ≤ 100) (hrp_lt : R.rp < 256) (hoi_lt : R.oi < 256)
    (hoi_ne : R.oi + 1 < qs.length → (qs.getD R.oi dq).1.1 ≠ 0)
    (hoi_eq : R.oi + 1 < qs.length → qs.getD R.oi dq = qs.getD (R.oi + 1) dq)
    (hclip : R.clip = true → ∀ q ∈ qs, q.1.1 = 0 → 0 ≤ q.2.1)
    (hvlo_bd : ∀ i < qs.length, -2 ^ 27 ≤ vloF R i ∧ vloF R i ≤ 2 ^ 27)
    (hvhi_bd : ∀ i < qs.length, -2 ^ 27 ≤ vhiF R i ∧ vhiF R i ≤ 2 ^ 27)
    (hgs : ∀ g ∈ gs, g.1 < 16 ∧ g.2.1 < 256 ∧ 0 < g.2.2 ∧ g.2.2 < 65536) (hgs_len : gs.length < 100)
    (hs : ∀ tp < gprod gs, ∃ pa pb, pa ≤ tp ∧ tp < pb ∧
      (ScalarJ16.jSearch caps PRl (qs.map Prod.fst) R V W bm fuel gs js pa pb = false ∨
      Ride.jSearch caps PRl (qs.map Prod.fst) R V W bm fuel gs js pa pb = false ∨
      Slope.jSearch caps PRl (qs.map Prod.fst) R V W bm fuel gs js pa pb = false)) :
    JV 7 qs (V : ℤ) W bm := by
  subst hsm
  have hRun : RunOK 7 qs W (maxLeN (kdF (qs.map Prod.fst)) qs.length) (capF caps) (fun x => PRl.getD x 0)
      (kdF (qs.map Prod.fst)) (loF (qs.map Prod.fst)) (hiF (qs.map Prod.fst))
      (fun i y x => decide (x ≤ BfOf 7 (capF caps) (fun x => PRl.getD x 0) qs i y))
      (fun i u y x => decide (x ≤ bestStep (capF caps) (fun x => PRl.getD x 0) 6 (u + 1, 0, 0)
        (BfOf 7 (capF caps) (fun x => PRl.getD x 0) qs i) y))
      (fun i b r d x => decide (x ≤ fG (capF caps) (fun x => PRl.getD x 0)
          (BfOf 7 (capF caps) (fun x => PRl.getD x 0) qs i) (loF (qs.map Prod.fst) i) (hiF (qs.map Prod.fst) i) (vloF R i) b r d) &&
        (!R.clip || decide (0 ≤ fG (capF caps) (fun x => PRl.getD x 0)
          (BfOf 7 (capF caps) (fun x => PRl.getD x 0) qs i) (loF (qs.map Prod.fst) i) (hiF (qs.map Prod.fst) i) (vloF R i) b r d)))
      R := by
    refine ⟨by omega, hc, hsm_le, fun _ _ => ⟨rfl, rfl, rfl⟩, hR, hpa, hab, hXL, hoi_ne, hclip,
      fun i y x _ _ hx => decide_eq_true hx,
      fun i u y x _ _ _ hx => decide_eq_true hx,
      fun i b r d x _ _ _ hx hcl => ?_⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    refine ⟨hx, ?_⟩
    by_cases h : R.clip = true
    · exact Or.inr (hcl h)
    · exact Or.inl (Bool.eq_false_iff.mpr h)
  have hP_le : ∀ t x, capF caps t x ≤ 200 := capF_le_of_hcaps hcaps
  have hPR_le : ∀ x, PRl.getD x 0 ≤ 200 := PRl_getD_le_of_hPR hPR
  have hspecs_lt : ∀ j < qs.length, loF (qs.map Prod.fst) j < 256 ∧ hiF (qs.map Prod.fst) j < 256 := by
    intro j hj
    have hsp := hspecs (qs[j]'hj) (List.getElem_mem hj)
    have hlt_m : j < (qs.map Prod.fst).length := by simp [hj]
    unfold loF hiF
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_m, Option.getD_some]
    simp [hsp.2.1, hsp.2.2]
  have hoi_kd_ne : R.oi + 1 < qs.length → kdF (qs.map Prod.fst) R.oi ≠ 0 := by
    intro hlt
    have hne' := hoi_ne hlt
    have hj : R.oi < qs.length := by omega
    have hlt_m : R.oi < (qs.map Prod.fst).length := by simp [hj]
    unfold kdF
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_m, Option.getD_some]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at hne'
    simpa using hne'
  by_contra hfail
  obtain ⟨Ls, hce, hmin, hnf, hnoJS, kd0, R1, S1, Post1, rfl, hseed⟩ :=
    normal hfail
  obtain ⟨q0, qpost, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hfa := List.forall₂_cons.mp hce.1
  have M : J16.MinAtV 7 (q0 :: qpost) (V : ℤ) W bm [] [] q0 ((kd0, List.range' 1 7 :: R1) :: S1) qpost Post1 :=
    ⟨rfl, List.Forall₂.nil, hfa.1, hfa.2, hce.2.1, hce.2.2.1, hce.2.2.2, hmin⟩
  have hnf' : NF 7 (q0 :: qpost) R.rp R.pa R.pb R.ph R.oi ([] ++ ((kd0, List.range' 1 7 :: R1) :: S1) :: Post1) := by
    simpa using hnf
  have hseq := M.hS.1.1.isSeq
  obtain ⟨⟨hR1, hperm, hdoor, hpw⟩, _⟩ := rowOk_of_split (by omega) (u := []) hseq
  have hend := J16.along_minV (enc := encB 7) (gi := 0) (gr := 0) hRun Post1 qpost [] [] q0 _ M hnf'
  have hm0 : q0.1.1 ≠ 0 → -((7 - 1 : ℕ) : ℤ) < valK 7 ((kd0, List.range' 1 7 :: R1) :: S1) := by
    intro h0
    have h1 := J15.valK_single_gt (k := 7) (kd := kd0) (v := List.range' 1 7) (by omega) hR1
    cases S1 with
    | nil => exact h1
    | cons y w'' =>
      have h2 := M.rec_lt h0 (u := [(kd0, List.range' 1 7 :: R1)]) (x := y) (w := w'') rfl (by simp)
      linarith
  have hinner := J16.inner_minV (enc := encB 7) (gi := 0) (gr := 0) hRun M hnf' hend S1
    [(kd0, List.range' 1 7 :: R1)] (-6) 0 0 rfl (by simp) hm0 (J16.potI_one R.pa R.pb R.ph _)
  have f2 : linksT [(kd0, List.range' 1 7 :: R1)] = 0 := rfl
  have f3 : [(kd0, List.range' 1 7 :: R1)].length = 1 := rfl
  have f4 : holesT 7 [(kd0, List.range' 1 7 :: R1)] = 5 - R1.length := by simp [holesT]
  have f7 : firstB ((kd0, List.range' 1 7 :: R1) :: S1) = List.range' 1 7 := rfl
  have f8 := lastB_snoc [] kd0 (List.range' 1 7) R1
  have f9 : blocksR [(kd0, List.range' 1 7 :: R1)] = List.range' 1 7 :: R1 := by simp [blocksR]
  rw [List.nil_append] at f8
  rw [f2, f3, f4, f7, f8, f9] at hinner
  simp only [List.map_nil, List.sum_nil, sub_zero, Nat.sub_zero, List.length_nil] at hinner
  have hA_true := J16.along_map2 (G3 := fun _ _ _ => True) (E3 := fun _ _ _ => True)
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) (S1 ++ flatJ Post1)
    0 0 1 (5 - R1.length) V W (-6) 0 0 (List.range' 1 7)
    ((List.range' 1 7 :: R1).getLast (List.cons_ne_nil _ _)) (List.range' 1 7 :: R1) hinner hinner
  obtain ⟨tp, htp, hP⟩ := J16.along_gates gs (fun g hg => (hgs g hg).2.2.1) (S1 ++ flatJ Post1)
    0 0 1 (5 - R1.length) V W (-6) 0 0 (List.range' 1 7)
    ((List.range' 1 7 :: R1).getLast (List.cons_ne_nil _ _)) (List.range' 1 7 :: R1) hA_true
  obtain ⟨pa, pb, hpa_le, htp_lt, hjSearch⟩ := hs tp htp
  have hrun_false : runJointPart (buildJoint caps PRl ((q0 :: qpost).map Prod.fst) R V W bm fuel gs js) tp = false ∨
      Ride.runJointPart (buildJoint caps PRl ((q0 :: qpost).map Prod.fst) R V W bm fuel gs js) tp = false ∨
      Slope.runJointPart (buildJoint caps PRl ((q0 :: qpost).map Prod.fst) R V W bm fuel gs js) tp = false := by
    rcases hjSearch with hjSearch | hjSearch
    · left
      unfold ScalarJ16.jSearch at hjSearch
      by_cases h1 : (pb == pa + 1) = true
      · rw [ite_eq_left h1] at hjSearch
        have htp_eq : tp = pa := by have := beq_iff_eq.mp h1; omega
        rw [htp_eq]; exact hjSearch
      · rw [ite_eq_right h1] at hjSearch
        exact par_false_j hjSearch tp hpa_le htp_lt
    right
    rcases hjSearch with hjSearch | hjSearch
    · left
      unfold Ride.jSearch at hjSearch
      by_cases h1 : (pb == pa + 1) = true
      · rw [ite_eq_left h1] at hjSearch
        have htp_eq : tp = pa := by have := beq_iff_eq.mp h1; omega
        rw [htp_eq]; exact hjSearch
      · rw [ite_eq_right h1] at hjSearch
        exact par_false_j hjSearch tp hpa_le htp_lt
    right
    unfold Slope.jSearch at hjSearch
    by_cases h1 : (pb == pa + 1) = true
    · rw [ite_eq_left h1] at hjSearch
      have htp_eq : tp = pa := by have := beq_iff_eq.mp h1; omega
      rw [htp_eq]; exact hjSearch
    · rw [ite_eq_right h1] at hjSearch
      exact par_false_j hjSearch tp hpa_le htp_lt

  have hbud : Bud bm 0 [] ((List.range' 1 7 :: R1) ++ blocksR (S1 ++ flatJ Post1)) := by
    have e : (List.range' 1 7 :: R1) ++ blocksR (S1 ++ flatJ Post1) =
        blocksR ((((kd0, List.range' 1 7 :: R1) :: S1) :: Post1).flatten) := by
      rw [blocksR_append, blocksR_flatJ]
      show _ = blocksR (((kd0, List.range' 1 7 :: R1) :: S1) ++ Post1.flatten)
      rw [blocksR_append, J15.blocksR_cons, List.append_assoc]
    have hsh := hce.2.1; unfold Sh at hsh; unfold Bud; rw [e, List.nil_append]
    have hcls0 : clsCount [] = 0 := rfl; omega
  have hnoJS_along : NoJSAlongJ ((List.range' 1 7 :: R1).getLast (List.cons_ne_nil _ _)) (S1 ++ flatJ Post1) := by
    apply noJSAlongJ_of_noJS_piece S1 (flatJ Post1) _ (kd0, List.range' 1 7 :: R1) (List.cons_ne_nil _ _) rfl
      (hnoJS _ List.mem_cons_self)
      (fun x hx => M.hS.1.1.le_one x (List.mem_cons_of_mem _ hx))
      (fun x hx => M.hS.1.1.isSeq.pieces_ne x (List.mem_cons_of_mem _ hx))
    intro l _
    apply noJSAlongJ_flatJ Post1
    intro L hL
    have hLmem : L ∈ (((kd0, List.range' 1 7 :: R1) :: S1) :: Post1) := List.mem_cons_of_mem _ hL
    obtain ⟨qL, _, hqL⟩ := J15.forall₂_mem hfa.2 L hL
    exact ⟨hnoJS L hLmem, hqL.1.1.le_one, hqL.1.1.isSeq.pieces_ne, hqL.1.1.ne_nil⟩
  have hpiece_len : ∀ q L, q ∈ q0 :: qpost → IsPieceV 7 q L → wtK 7 L ≤ W → L.length < 250 := by
    intro q L hq hL hwt
    by_cases h0 : q.1.1 = 0
    · have hring := hc.ring q hq h0 L hL (by unfold wtK at hwt; omega)
      dsimp only at hring
      have := hPR_le (holesT 7 L); omega
    · have hw := hL.1; unfold IsPieceW at hw; rw [ite_eq_right h0] at hw
      have hsmq := hsm_le q hq
      have hcap := hc.seq (linksT L) (by omega) L hw.1 hw.2.2.1 rfl (by unfold wtK at hwt; omega)
      have := hP_le (linksT L) (holesT 7 L); omega
  have hS1_len : ((kd0, List.range' 1 7 :: R1) :: S1).length < 250 := by
    have hsW := M.sumW
    exact hpiece_len q0 _ List.mem_cons_self M.hS.1 (by omega)
  have hplen : PieceLenOk 1 (S1 ++ flatJ Post1) := by
    apply pieceLenOk_piece S1 (flatJ Post1) 1 (by simp only [List.length_cons] at hS1_len; omega)
      (fun x hx => M.hS.1.1.le_one x (List.mem_cons_of_mem _ hx))
    intro r' hr'
    apply pieceLenOk_flatJ Post1 _ r' (by simp only [List.length_cons] at hS1_len; omega)
    intro L hL
    obtain ⟨qL, hqL_mem, hqL⟩ := J15.forall₂_mem hfa.2 L hL
    have hL_wt : wtK 7 L ≤ W := by
      have hle_sum : ∀ (l : List ℕ) x, x ∈ l → x ≤ l.sum := fun l => by
        induction l with
        | nil => simp
        | cons a t ih =>
          intro x hx; rcases List.mem_cons.mp hx with rfl | h
          · simp
          · have := ih x h; simp; omega
      have h1 : wtK 7 L ≤ (Post1.map (wtK 7)).sum := hle_sum _ _ (List.mem_map_of_mem hL)
      have := M.sumW; omega
    exact ⟨hpiece_len qL L (List.mem_cons_of_mem _ hqL_mem) hqL.1 hL_wt,
      hqL.1.1.le_one, hqL.1.1.ne_nil⟩
  have h5R1_le_W : 5 - R1.length ≤ W := by
    have h1 : 5 - R1.length ≤ wtK 7 ((kd0, List.range' 1 7 :: R1) :: S1) := by
      unfold wtK
      have h2 := PS.holesT_append (k := 7) [(kd0, List.range' 1 7 :: R1)] S1
      simp only [List.cons_append, List.nil_append] at h2
      rw [f4] at h2; omega
    have h3 := M.sumW; simp only [List.map_nil, List.sum_nil] at h3; omega

  set bj := buildJoint caps PRl ((q0 :: qpost).map Prod.fst) R V W bm fuel gs js
  set ds := digs bj.gs tp
  obtain ⟨ctx, hctx_def⟩ : ∃ ctx : ScalarJ16Ctx, ctx = { bj.ctx0 with
    gatePi := ByteArray.mk (Array.ofFn (n := ds.length) fun i => UInt8.ofNat (ds[i.val]!.1)),
    gateR  := ByteArray.mk (Array.ofFn (n := ds.length) fun i => UInt8.ofNat (ds[i.val]!.2.1)),
    gateMod := packU16Arr (Array.ofFn (n := ds.length) fun i => UInt32.ofNat (ds[i.val]!.2.2.1)),
    gateDig := packU16Arr (Array.ofFn (n := ds.length) fun i => UInt32.ofNat (ds[i.val]!.2.2.2)),
    ng := UInt32.ofNat ds.length } := ⟨_, rfl⟩
  have hvc : ValidJCtx caps PRl (q0 :: qpost) R W bm gs js tp ctx := by
    rw [hctx_def]
    exact buildJoint_valid (caps := caps) (PRl := PRl) (qs := q0 :: qpost) (R := R)
      (V := V) (W := W) (bm := bm) (fuel := fuel) (gs := gs) (js := js) (tp := tp)
      hnp hW hS hcaps hPR hspecs habh hgs hgs_len
  have hlive0 : liveFast ctx (UInt32.ofNat 0) (UInt32.ofNat 0) (UInt32.ofNat 1)
      (UInt32.ofNat (5 - R1.length)) (Int64.ofInt V) (UInt32.ofNat W) (Int64.ofInt (-6)) = true :=
    liveFast_of_along hvc hnp hW hS hcaps hPR hRun (by simp) (by omega) (by omega) (by omega)
      (le_refl W) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by
        have haux : ∀ n, kdF ((q0 :: qpost).map Prod.fst) 0 ≤ maxLeN (kdF ((q0 :: qpost).map Prod.fst)) n := by
          intro n; induction n with | zero => exact le_refl _ | succ n ih => exact le_trans ih (le_max_left _ _)
        exact haux (q0 :: qpost).length)
      (fun h0 => Nat.pos_of_ne_zero h0) hP
  have hmk_bit : ((computeMask ctx 0 0 1 0 (Int64.ofInt V) (UInt32.ofNat W) (-6)).toNat >>> R1.length) % 2 = 1 :=
    computeMask_bit_of_live (ctx := ctx) (i := 0) (t := 0) (r := 1) (d := 0) (b := W)
      (j := R1.length) (a := Int64.ofInt V) (m := (-6 : Int64))
      (by omega) (by omega) hW (by omega) (by omega) (by simpa using hlive0)
  have hmk_ne : ¬ (computeMask ctx 0 0 1 0 (Int64.ofInt V) (UInt32.ofNat W) (-6) == 0) = true := by
    simp only [beq_iff_eq]; intro h0; rw [h0] at hmk_bit; simp at hmk_bit
  have hst_eq : bj.st = UInt32.ofNat (encB 7 (List.range' 1 7)) := by
    dsimp only [bj, buildJoint]
    exact congrArg UInt32.ofNat ((PS.encB_enc 7 (by omega) (by omega)).st_eq).symm
  have hM0_sz : (ByteArray.mk (Array.replicate bj.sz 0)).size = (permCodes 7 7).length := by
    simp [ByteArray.size, bj, buildJoint]
  have hM0_get : ∀ j, (ByteArray.mk (Array.replicate bj.sz 0)).get! j = 0 := fun j =>
    S.get!_marks0 bj.sz j
  rcases hrun_false with hrun_false | hrun_false
  · have hzero : (walkJFast ctx (fun n e du M' =>
        go ctx (UInt32.ofNat fuel) (packSt 0 0 1 n (UInt32.ofNat W) du (UInt32.ofNat (encB 7 (List.range' 1 7))) e)
          (packI32Pair (Int64.ofInt V) (-6)) 0 M')
        (UInt8.ofNat 1) 6 (computeMask ctx 0 0 1 0 (Int64.ofInt V) (UInt32.ofNat W) (-6))
        0 (UInt32.ofNat (encB 7 (List.range' 1 7))) (ByteArray.mk (Array.replicate bj.sz 0))).size = 0 := by
      apply walkJFast_complete hvc hbm _ (fun n e du' M'' hM'' => go_id ctx fuel _ _ _ M'' (by omega) hM'')
        (UInt8.ofNat 1) 1 (le_of_eq (J15.toNat_ofNat8 (by omega)))
        R1 6 _ 0 (List.range' 1 7) (ByteArray.mk (Array.replicate bj.sz 0)) [] [] (blocksR (S1 ++ flatJ Post1))
        (by decide) (by omega) hmk_bit (by omega) hperm hdoor hM0_sz
        (PS.minv_marks0 (encB 7) (fun i => (ciTab 7 (permCodes 7 7))[i]!) bj.sz)
        (fun j hj => by rw [hM0_get] at hj; exact absurd hj (by decide))
        (fun j => by rw [hM0_get]; decide) (by simp) (by simp) (by simp) hpw hbud
      intro M' du' hM'sz hdu' hM' hC' hB' hbud'
      have h0_pair : (0 : UInt64) = packI32Pair (Int64.ofInt 0) (Int64.ofInt 0) := by decide
      have hneg6 : (-6 : Int64) = Int64.ofInt (-6) := rfl
      have h0_u : (0 : UInt32) = UInt32.ofNat 0 := rfl
      have h1_u : (1 : UInt32) = UInt32.ofNat 1 := rfl
      rw [h0_pair, hneg6, h0_u, h1_u]
      exact go_complete hvc hnp hW hS hbm hcaps hPR habh hrp_lt hoi_lt hoi_kd_ne hvlo_bd hvhi_bd hspecs_lt hRun
        (S1 ++ flatJ Post1) fuel 0 0 1 (5 - R1.length) W du' V (-6) 0 0
        (List.range' 1 7) ((List.range' 1 7 :: R1).getLast (List.cons_ne_nil _ _))
        (List.range' 1 7 :: R1) (List.range' 1 7 :: R1) M'
        hfuel (by simp) (by omega) hplen h5R1_le_W (le_refl W) (by omega)
        hdu' (fun h0 => Nat.pos_of_ne_zero h0) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
        (hperm _ (List.getLast_mem _)) (PS.permW_range' 7) hperm hperm hM'sz
        (by simpa using hM') (by simpa using hC') hB' hbud' (fun _ => hnoJS_along) (Seven.Rim.allPieces fence M) hP
    have htrue : runJointPart bj tp = true := by
      unfold runJointPart
      change (if (computeMask _ 0 0 1 0 (Int64.ofInt V) (UInt32.ofNat W) (-6) == 0) = true then false
        else (walkJFast _ (fun n e du M' =>
          go _ (UInt32.ofNat fuel) (packSt 0 0 1 n (UInt32.ofNat W) du bj.st e)
            (packI32Pair (Int64.ofInt V) (-6)) 0 M')
          (UInt8.ofNat 1) 6 (computeMask _ 0 0 1 0 (Int64.ofInt V) (UInt32.ofNat W) (-6))
          0 bj.st (ByteArray.mk (Array.replicate bj.sz 0))).usize == 0) = true
      rw [← hctx_def, ite_eq_right hmk_ne, hst_eq]
      exact (ba_usize_eq_zero_iff (by omega)).mpr hzero
    rw [hrun_false] at htrue
    cases htrue
  rcases hrun_false with hrun_false | hrun_false
  · have hzero : (walkJFast ctx (fun n e du M' =>
        Ride.go ctx n (UInt32.ofNat fuel) (packSt 0 0 1 n (UInt32.ofNat W) du (UInt32.ofNat (encB 7 (List.range' 1 7))) e)
          (packI32Pair (Int64.ofInt V) (-6)) 0 M')
        (UInt8.ofNat 1) 6 (computeMask ctx 0 0 1 0 (Int64.ofInt V) (UInt32.ofNat W) (-6))
        0 (UInt32.ofNat (encB 7 (List.range' 1 7))) (ByteArray.mk (Array.replicate bj.sz 0))).size = 0 := by
      apply walkJFast_complete hvc hbm _ (fun n e du' M'' hM'' => ride_id ctx fuel n _ _ _ M'' (by omega) hM'')
        (UInt8.ofNat 1) 1 (le_of_eq (J15.toNat_ofNat8 (by omega)))
        R1 6 _ 0 (List.range' 1 7) (ByteArray.mk (Array.replicate bj.sz 0)) [] [] (blocksR (S1 ++ flatJ Post1))
        (by decide) (by omega) hmk_bit (by omega) hperm hdoor hM0_sz
        (PS.minv_marks0 (encB 7) (fun i => (ciTab 7 (permCodes 7 7))[i]!) bj.sz)
        (fun j hj => by rw [hM0_get] at hj; exact absurd hj (by decide))
        (fun j => by rw [hM0_get]; decide) (by simp) (by simp) (by simp) hpw hbud
      intro M' du' hM'sz hdu' hM' hC' hB' hbud'
      have h0_pair : (0 : UInt64) = packI32Pair (Int64.ofInt 0) (Int64.ofInt 0) := by decide
      have hneg6 : (-6 : Int64) = Int64.ofInt (-6) := rfl
      have h0_u : (0 : UInt32) = UInt32.ofNat 0 := rfl
      have h1_u : (1 : UInt32) = UInt32.ofNat 1 := rfl
      rw [h0_pair, hneg6, h0_u, h1_u]
      exact ride_complete hvc hnp hW hS hbm hcaps hPR habh hrp_lt hoi_lt hoi_kd_ne hvlo_bd hvhi_bd hspecs_lt hRun
        (S1 ++ flatJ Post1) fuel (UInt32.ofNat (6 - 1 - R1.length)) 0 0 1 (5 - R1.length) W du' V (-6) 0 0
        (List.range' 1 7) ((List.range' 1 7 :: R1).getLast (List.cons_ne_nil _ _))
        (List.range' 1 7 :: R1) (List.range' 1 7 :: R1) M'
        hfuel (by simp) (by omega) hplen h5R1_le_W (le_refl W) (by omega)
        hdu' (fun h0 => Nat.pos_of_ne_zero h0) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
        (hperm _ (List.getLast_mem _)) (PS.permW_range' 7) hperm hperm hM'sz
        (by simpa using hM') (by simpa using hC') hB' hbud' (fun _ => hnoJS_along) (Seven.Rim.allPieces fence M) (MeritJ16.Ride.start M) hP
    have htrue : Ride.runJointPart bj tp = true := by
      unfold Ride.runJointPart
      change (if (computeMask _ 0 0 1 0 (Int64.ofInt V) (UInt32.ofNat W) (-6) == 0) = true then false
        else (walkJFast _ (fun n e du M' =>
          Ride.go _ n (UInt32.ofNat fuel) (packSt 0 0 1 n (UInt32.ofNat W) du bj.st e)
            (packI32Pair (Int64.ofInt V) (-6)) 0 M')
          (UInt8.ofNat 1) 6 (computeMask _ 0 0 1 0 (Int64.ofInt V) (UInt32.ofNat W) (-6))
          0 bj.st (ByteArray.mk (Array.replicate bj.sz 0))).usize == 0) = true
      rw [← hctx_def, ite_eq_right hmk_ne, hst_eq]
      exact (ba_usize_eq_zero_iff (by omega)).mpr hzero
    rw [hrun_false] at htrue
    cases htrue
  have hzero : (walkJFast ctx (fun n e du M' =>
      Slope.go ctx Seven.RingSlope.initial (UInt32.ofNat (encB 7 (List.range' 1 7))) (UInt32.ofNat (encB 7 (List.range' 1 7))) (UInt32.ofNat (encB 7 (List.range' 1 7))) (UInt32.ofNat (encB 7 (List.range' 1 7))) n (UInt32.ofNat fuel) (packSt 0 0 1 n (UInt32.ofNat W) du (UInt32.ofNat (encB 7 (List.range' 1 7))) e)
        (packI32Pair (Int64.ofInt V) (-6)) 0 M')
      (UInt8.ofNat 1) 6 (computeMask ctx 0 0 1 0 (Int64.ofInt V) (UInt32.ofNat W) (-6))
      0 (UInt32.ofNat (encB 7 (List.range' 1 7))) (ByteArray.mk (Array.replicate bj.sz 0))).size = 0 := by
    apply walkJFast_complete hvc hbm _ (fun n e du' M'' hM'' => fuse_id ctx fuel Seven.RingSlope.initial (UInt32.ofNat (encB 7 (List.range' 1 7))) (UInt32.ofNat (encB 7 (List.range' 1 7))) (UInt32.ofNat (encB 7 (List.range' 1 7))) (UInt32.ofNat (encB 7 (List.range' 1 7))) n _ _ _ M'' (by omega) hM'')
      (UInt8.ofNat 1) 1 (le_of_eq (J15.toNat_ofNat8 (by omega)))
      R1 6 _ 0 (List.range' 1 7) (ByteArray.mk (Array.replicate bj.sz 0)) [] [] (blocksR (S1 ++ flatJ Post1))
      (by decide) (by omega) hmk_bit (by omega) hperm hdoor hM0_sz
      (PS.minv_marks0 (encB 7) (fun i => (ciTab 7 (permCodes 7 7))[i]!) bj.sz)
      (fun j hj => by rw [hM0_get] at hj; exact absurd hj (by decide))
      (fun j => by rw [hM0_get]; decide) (by simp) (by simp) (by simp) hpw hbud
    intro M' du' hM'sz hdu' hM' hC' hB' hbud'
    have h0_pair : (0 : UInt64) = packI32Pair (Int64.ofInt 0) (Int64.ofInt 0) := by decide
    have hneg6 : (-6 : Int64) = Int64.ofInt (-6) := rfl
    have h0_u : (0 : UInt32) = UInt32.ofNat 0 := rfl
    have h1_u : (1 : UInt32) = UInt32.ofNat 1 := rfl
    rw [h0_pair, hneg6, h0_u, h1_u]
    exact fuse_complete hvc hnp hW hS hbm hcaps hPR habh hrp_lt hoi_lt hoi_kd_ne hvlo_bd hvhi_bd hspecs_lt hRun
      (S1 ++ flatJ Post1) fuel Seven.RingSlope.initial (List.range' 1 7) (List.range' 1 7) (List.range' 1 7) (List.range' 1 7) (UInt32.ofNat (6 - 1 - R1.length)) 0 0 1 (5 - R1.length) W du' V (-6) 0 0
      (List.range' 1 7) ((List.range' 1 7 :: R1).getLast (List.cons_ne_nil _ _))
      (List.range' 1 7 :: R1) (List.range' 1 7 :: R1) M'
      hfuel (by simp) (by omega) hplen h5R1_le_W (le_refl W) (by omega)
      hdu' (fun h0 => Nat.pos_of_ne_zero h0) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (hperm _ (List.getLast_mem _)) (PS.permW_range' 7) hperm hperm hM'sz
      (by simpa using hM') (by simpa using hC') hB' hbud' (fun _ => hnoJS_along) (Seven.Rim.allPieces fence M) (MeritJ16.Ride.start M) (Seven.Splice.allPieces M (List.cons_ne_nil _ _) (List.range' 1 7) (List.range' 1 7) (List.range' 1 7) (List.range' 1 7)) hseed hP
  have htrue : Slope.runJointPart bj tp = true := by
    unfold Slope.runJointPart
    change (if (computeMask _ 0 0 1 0 (Int64.ofInt V) (UInt32.ofNat W) (-6) == 0) = true then false
      else (walkJFast _ (fun n e du M' =>
        Slope.go _ Seven.RingSlope.initial bj.st bj.st bj.st bj.st n (UInt32.ofNat fuel) (packSt 0 0 1 n (UInt32.ofNat W) du bj.st e)
          (packI32Pair (Int64.ofInt V) (-6)) 0 M')
        (UInt8.ofNat 1) 6 (computeMask _ 0 0 1 0 (Int64.ofInt V) (UInt32.ofNat W) (-6))
        0 bj.st (ByteArray.mk (Array.replicate bj.sz 0))).usize == 0) = true
    rw [← hctx_def, ite_eq_right hmk_ne, hst_eq]
    exact (ba_usize_eq_zero_iff (by omega)).mpr hzero
  rw [hrun_false] at htrue
  cases htrue

end SuperpermLowerBounds.SlopeFuseSound
