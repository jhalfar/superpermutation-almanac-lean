import Fast7.Swift

/- The table search of Fast7.Swift gives the result of the search of Fast7.Bulk for all
   arguments. Both searches work on the same mark table. Its entries stay below 64
   (two rows share a call only at depth below 62), so the 64-bit set of active tags
   agrees with the natural-number set of Fast7.Hinge. The tables are not described by
   lemmas: the comparisons that run before the search give every fact used here. -/
namespace SuperpermLowerBounds.Seven.Ports.Swift
open Diagram Packed Hinge
open Bulk (Span)
open Braid (Pack Plans mode)
open Flash (Choices choose)
open Bytes

/-- A mark table of the fixed size whose entries are tags below 64. -/
def Good (sz : Nat) (B : ByteArray) : Prop := B.size = sz ∧ ∀ i, B.get! i < 64

def Post (sz : Nat) (Z : ByteArray) : Prop := Z.size = 0 ∨ Good sz Z

def Sim (sz : Nat) (zF zN : ByteArray) : Prop := zF = zN ∧ Post sz zF

theorem good_set {sz : Nat} {B : ByteArray} (hB : Good sz B) (c : Nat) {v : UInt8} (hv : v < 64) :
    Good sz (B.set! c v) := by
  refine ⟨by rw [size_set!]; exact hB.1, fun i => ?_⟩
  rw [get!_set!]
  split
  · exact hv
  · exact hB.2 i

theorem sim_refl {sz : Nat} {B : ByteArray} (hB : Good sz B) : Sim sz B B := ⟨rfl, .inr hB⟩

theorem post_lt {sz : Nat} (hsz : sz < 4294967296) {Z : ByteArray} (h : Post sz Z) :
    Z.size < 4294967296 := by
  rcases h with h | h
  · omega
  · rw [h.1]; exact hsz

theorem sim_set {sz : Nat} (hsz : sz < 4294967296) {zF zN : ByteArray} (h : Sim sz zF zN)
    (c : UInt32) {v : UInt8} (hv : v < 64) : Sim sz (mset zF c v) (zN.set! c.toNat v) := by
  obtain ⟨rfl, hp⟩ := h
  rw [mset_eq (post_lt hsz hp)]
  refine ⟨rfl, ?_⟩
  rcases hp with hp | hp
  · left; rw [size_set!]; exact hp
  · right; exact good_set hp _ hv

theorem sim_then {sz : Nat} {aF aN : ByteArray} {fF fN : ByteArray → ByteArray}
    (h : Sim sz aF aN) (hf : ∀ B, Good sz B → Sim sz (fF B) (fN B)) :
    Sim sz (if aF.size == 0 then aF else fF aF) (if aN.size == 0 then aN else fN aN) := by
  obtain ⟨rfl, hp⟩ := h
  by_cases h0 : aF.size = 0
  · simp only [h0, beq_self_eq_true, ite_true]
    exact ⟨rfl, .inl h0⟩
  · have hg : Good sz aF := by
      rcases hp with hp | hp
      · exact absurd hp h0
      · exact hp
    simp only [beq_iff_eq, h0, ite_false]
    exact hf aF hg

theorem busy_eq (occ : UInt64) {v : UInt8} (hv : v < 64) :
    busy occ v = Hinge.busy occ.toNat v := by
  have h : v.toNat < 64 := hv
  simp only [busy, Hinge.busy, Nat.testBit]
  congr 2
  rw [Bool.eq_iff_iff]
  simp [← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt h, Nat.and_comm]

theorem activate_eq (occ : UInt64) {v : UInt8} (hv : v < 64) :
    (activate occ v).toNat = Hinge.activate occ.toNat v := by
  have h : v.toNat < 64 := hv
  have h2 : v.toNat ^^^ 1 < 64 := Nat.xor_lt_two_pow (n := 6) h (by decide)
  have h3 : 1 <<< (v.toNat ^^^ 1) < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.pow_lt_pow_right (by decide) h2
  simp only [activate, Hinge.activate]
  split
  · rfl
  · simp [UInt64.toNat_or, UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt h2,
      Nat.mod_eq_of_lt h3]

/-! ### One row -/

theorem point_sim {sz : Nat} (hsz : sz < 4294967296) {rows : ByteArray} {fnF : Call}
    {fnN : Hinge.Call} {top : UInt8} {tailF : UInt32 → UInt64 → ByteArray → ByteArray}
    {tailN : Nat → Nat → ByteArray → ByteArray} {h k : UInt32} {cN dN : Nat}
    (hc : (rd16 rows k).toNat = cN)
    (hfn : ∀ (z : UInt64) (B' : ByteArray), Good sz B' →
      Sim sz (fnF h (rd16 rows (k+12)) top z B') (fnN h.toNat dN top.toNat z.toNat B'))
    (htail : ∀ (m' : UInt32) (z : UInt64) (B' : ByteArray), Good sz B' →
      Sim sz (tailF m' z B') (tailN m'.toNat z.toNat B'))
    (m : UInt32) (occ : UInt64) (B : ByteArray) (hB : Good sz B) :
    Sim sz (point rows fnF top tailF h k m occ B)
      (Hinge.point fnN top.toNat tailN h.toNat cN dN m.toNat occ.toNat B) := by
  have hBs : B.size < 4294967296 := by rw [hB.1]; exact hsz
  have htag : B.get! cN < 64 := hB.2 cN
  simp only [point, Hinge.point, zero32, mod2_32, mget_eq hBs, mset_eq hBs, hc,
    busy_eq occ htag]
  split
  · exact sim_refl hB
  split
  · exact sim_refl hB
  have hB1 : Good sz (B.set! cN 1) := good_set hB cN (by decide)
  have h1 : Sim sz
      (if m.toNat % 2 == 1 then fnF h (rd16 rows (k+12)) top (activate occ (B.get! cN)) (B.set! cN 1)
        else B.set! cN 1)
      (if m.toNat % 2 == 1 then fnN h.toNat dN top.toNat (Hinge.activate occ.toNat (B.get! cN)) (B.set! cN 1)
        else B.set! cN 1) := by
    split
    · rw [← activate_eq occ htag]; exact hfn _ _ hB1
    · exact sim_refl hB1
  have h2 := sim_then (fF := fun B1 => mset (tailF (m/2) (activate occ (B.get! cN)) B1) (rd16 rows k) (B.get! cN))
    (fN := fun B1 => (tailN (m.toNat/2) (Hinge.activate occ.toNat (B.get! cN)) B1).set! cN (B.get! cN)) h1
    (fun B1 hB1 => by
      have := sim_set hsz (htail (m/2) (activate occ (B.get! cN)) B1 hB1) (rd16 rows k) htag
      rw [hc, activate_eq occ htag, half32] at this
      exact this)
  exact h2

/-- The 24 bytes at `r` hold the row `x`, and the ends of `x` are below `n`. -/
structure RowAt (rows : ByteArray) (n : Nat) (r : UInt32) (x : Row) : Prop where
  k0 : (rd16 rows r).toNat = x.keys.c0
  k1 : (rd16 rows (r+2)).toNat = x.keys.c1
  k2 : (rd16 rows (r+4)).toNat = x.keys.c2
  k3 : (rd16 rows (r+6)).toNat = x.keys.c3
  k4 : (rd16 rows (r+8)).toNat = x.keys.c4
  k5 : (rd16 rows (r+10)).toNat = x.keys.c5
  e0 : (rd16 rows (r+12)).toNat = x.ends.c0
  e1 : (rd16 rows (r+2+12)).toNat = x.ends.c1
  e2 : (rd16 rows (r+4+12)).toNat = x.ends.c2
  e3 : (rd16 rows (r+6+12)).toNat = x.ends.c3
  e4 : (rd16 rows (r+8+12)).toNat = x.ends.c4
  e5 : (rd16 rows (r+10+12)).toNat = x.ends.c5
  b0 : x.ends.c0 < n
  b1 : x.ends.c1 < n
  b2 : x.ends.c2 < n
  b3 : x.ends.c3 < n
  b4 : x.ends.c4 < n
  b5 : x.ends.c5 < n

theorem lightScan_eq {rows : ByteArray} {n : Nat} {r : UInt32} {x : Row} (hr : RowAt rows n r x)
    {B : ByteArray} (hB : B.size < 4294967296) (m : UInt32) :
    lightScan rows r B m = Hinge.lightScan x.keys B m.toNat := by
  simp only [lightScan, Hinge.lightScan, zero32, mod2_32, mget_eq hB, half32,
    hr.k0, hr.k1, hr.k2, hr.k3, hr.k4, hr.k5]

/-- The two continuations agree on rows that end below `n`. -/
def CallSim (sz n : Nat) (top : UInt8) (fnF : Call) (fnN : Hinge.Call) : Prop :=
  ∀ (h d : UInt32) (z : UInt64) (B : ByteArray), h.toNat < 6 → d.toNat < n → Good sz B →
    Sim sz (fnF h d top z B) (fnN h.toNat d.toNat top.toNat z.toNat B)

theorem strip_sim {sz n : Nat} (hsz : sz < 4294967296) {rows : ByteArray} {r : UInt32} {x : Row}
    (hr : RowAt rows n r x) {fnF : Call} {fnN : Hinge.Call} {top : UInt8}
    (hfn : CallSim sz n top fnF fnN) (m : UInt32) (occ : UInt64) (B : ByteArray)
    (hB : Good sz B) :
    Sim sz (strip rows r fnF top occ m B) (Hinge.strip x fnN top.toNat occ.toNat m.toNat B) := by
  have hBs : B.size < 4294967296 := by rw [hB.1]; exact hsz
  simp only [strip, Hinge.strip, lightScan_eq hr hBs]
  split
  · refine point_sim hsz (h := 5) hr.k0 (fun z B' hB' => ?_) (fun m5 z5 B5 h5 => ?_) m occ B hB
    · have := hfn 5 _ z B' (by decide) (by rw [hr.e0]; exact hr.b0) hB'
      rwa [hr.e0] at this
    refine point_sim hsz (h := 4) hr.k1 (fun z B' hB' => ?_) (fun m4 z4 B4 h4 => ?_) m5 z5 B5 h5
    · have := hfn 4 _ z B' (by decide) (by rw [hr.e1]; exact hr.b1) hB'
      rwa [hr.e1] at this
    refine point_sim hsz (h := 3) hr.k2 (fun z B' hB' => ?_) (fun m3 z3 B3 h3 => ?_) m4 z4 B4 h4
    · have := hfn 3 _ z B' (by decide) (by rw [hr.e2]; exact hr.b2) hB'
      rwa [hr.e2] at this
    refine point_sim hsz (h := 2) hr.k3 (fun z B' hB' => ?_) (fun m2 z2 B2 h2 => ?_) m3 z3 B3 h3
    · have := hfn 2 _ z B' (by decide) (by rw [hr.e3]; exact hr.b3) hB'
      rwa [hr.e3] at this
    refine point_sim hsz (h := 1) hr.k4 (fun z B' hB' => ?_) (fun m1 z1 B1 h1 => ?_) m2 z2 B2 h2
    · have := hfn 1 _ z B' (by decide) (by rw [hr.e4]; exact hr.b4) hB'
      rwa [hr.e4] at this
    refine point_sim hsz (h := 0) hr.k5 (fun z B' hB' => ?_) (fun m0 z0 B0 h0 => ?_) m1 z1 B1 h1
    · have := hfn 0 _ z B' (by decide) (by rw [hr.e5]; exact hr.b5) hB'
      rwa [hr.e5] at this
    exact sim_refl h0
  · exact sim_refl hB

/-! ### Two rows that share a call -/

theorem good_paint {sz : Nat} {B : ByteArray} (hB : Good sz B) (k : Reach) {u v : UInt8}
    (hu : u < 64) (hv : v < 64) : Good sz (Hinge.paint k u v B) := by
  unfold Hinge.paint
  exact good_set (good_set (good_set (good_set (good_set (good_set hB _ hu) _ hv) _ hv) _ hv) _ hv) _ hu

theorem paint_eq {rows : ByteArray} {n : Nat} {r : UInt32} {x : Row} (hr : RowAt rows n r x)
    {B : ByteArray} (hB : B.size < 4294967296) (u v : UInt8) :
    paint rows r u v B = Hinge.paint x.keys u v B := by
  simp only [paint, Hinge.paint, mset_eq, size_set!, hB, hr.k0, hr.k1, hr.k2, hr.k3, hr.k4, hr.k5]

theorem full_eq {rows : ByteArray} {n : Nat} {r : UInt32} {x : Row} (hr : RowAt rows n r x)
    {B : ByteArray} (hB : B.size < 4294967296) :
    full rows r B = Ports.full x.keys B := by
  simp only [full, Ports.full, mget_eq hB, hr.k0, hr.k1, hr.k2, hr.k3, hr.k4, hr.k5]

theorem sim_paint {sz n : Nat} (hsz : sz < 4294967296) {rows : ByteArray} {r : UInt32} {x : Row}
    (hr : RowAt rows n r x) {zF zN : ByteArray} (h : Sim sz zF zN) {u v : UInt8}
    (hu : u < 64) (hv : v < 64) : Sim sz (paint rows r u v zF) (Hinge.paint x.keys u v zN) := by
  obtain ⟨rfl, hp⟩ := h
  rw [paint_eq hr (post_lt hsz hp)]
  refine ⟨rfl, ?_⟩
  rcases hp with hp | hp
  · left
    simp only [Hinge.paint, size_set!]
    exact hp
  · right; exact good_paint hp _ hu hv

theorem coupled_sim {sz n : Nat} (hsz : sz < 4294967296) {rows : ByteArray} {rx ry : UInt32}
    {x y : Row} (hx : RowAt rows n rx x) (hy : RowAt rows n ry y) {fnF : Call} {fnN : Hinge.Call}
    {top : UInt8} (htop : top < 62) (hfn : CallSim sz n (top+2) fnF fnN)
    (occ : UInt64) (B : ByteArray) (hB : Good sz B) :
    Sim sz (coupled rows rx ry fnF top occ B) (Hinge.coupled x y fnN top.toNat occ.toNat B) := by
  have ht : top.toNat < 62 := htop
  have h1 : top.toNat.toUInt8 = top := by simp
  have h2 : (top.toNat + 1).toUInt8 = top + 1 := by
    apply UInt8.toNat_inj.mp
    simp [UInt8.toNat_add]
  have h3 : (top + 2).toNat = top.toNat + 2 := by
    simp [UInt8.toNat_add]; omega
  have g1 : top < 64 := by show top.toNat < 64; omega
  have g2 : top + 1 < 64 := by
    show (top + 1).toNat < 64
    simp [UInt8.toNat_add]; omega
  simp only [coupled, Hinge.coupled, h1, h2]
  have s1 := sim_paint hsz hy (sim_paint hsz hx (sim_refl hB) (u := 1) (v := top) (by decide) g1)
    (u := 1) (v := top + 1) (by decide) g2
  obtain ⟨e1, p1⟩ := s1
  have hg : Good sz (Hinge.paint y.keys 1 (top + 1) (Hinge.paint x.keys 1 top B)) :=
    good_paint (good_paint hB _ (by decide) g1) _ (by decide) g2
  rw [e1]
  have s2 := hfn 0 (rd16 rows (rx+10+12)) occ _ (by decide) (by rw [hx.e5]; exact hx.b5) hg
  rw [hx.e5, h3] at s2
  exact sim_then (fF := fun z => paint rows rx 0 0 (paint rows ry 0 0 z))
    (fN := fun z => Hinge.paint x.keys 0 0 (Hinge.paint y.keys 0 0 z)) s2
    (fun z hz => sim_paint hsz hx (sim_paint hsz hy (sim_refl hz) (by decide) (by decide))
      (by decide) (by decide))

theorem visitPair_sim {sz n : Nat} (hsz : sz < 4294967296) {rows : ByteArray} {rx ry : UInt32}
    {x y : Row} (hx : RowAt rows n rx x) (hy : RowAt rows n ry y) {fnF : Call} {fnN : Hinge.Call}
    (hfn : ∀ t : UInt8, t ≤ 63 → CallSim sz n t fnF fnN) (wide : Bool)
    {top : UInt8} (htop : top ≤ 63) (occ : UInt64) (m k : UInt32) (B : ByteArray) (hB : Good sz B) :
    Sim sz (visitPair rows wide rx ry fnF top occ m k B)
      (Hinge.visitPair wide x y fnN top.toNat occ.toNat m.toNat k.toNat B) := by
  have hBs : B.size < 4294967296 := by rw [hB.1]; exact hsz
  have hlt : decide (top < 62) = decide (top.toNat < 62) := by
    simp [UInt8.lt_iff_toNat_lt]
  simp only [visitPair, Hinge.visitPair, bit5_32, full_eq hx hBs, full_eq hy hBs, hlt]
  split
  · rename_i hc
    have ht : top < 62 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact UInt8.lt_iff_toNat_lt.mpr hc.1.1.1.1.2
    have ht2 : top + 2 ≤ 63 := by
      have : top.toNat < 62 := ht
      show (top + 2).toNat ≤ 63
      simp [UInt8.toNat_add]; omega
    have s1 := coupled_sim hsz hx hy ht (hfn _ ht2) occ B hB
    refine sim_then (fF := fun Z => if (strip rows rx fnF top occ (m % 32) Z).size == 0
        then strip rows rx fnF top occ (m % 32) Z
        else strip rows ry fnF top occ (k % 32) (strip rows rx fnF top occ (m % 32) Z))
      (fN := fun Z => if (Hinge.strip x fnN top.toNat occ.toNat (m.toNat % 32) Z).size == 0
        then Hinge.strip x fnN top.toNat occ.toNat (m.toNat % 32) Z
        else Hinge.strip y fnN top.toNat occ.toNat (k.toNat % 32)
          (Hinge.strip x fnN top.toNat occ.toNat (m.toNat % 32) Z)) s1
      (fun Z hZ => ?_)
    have s2 := strip_sim hsz hx (hfn _ htop) (m % 32) occ Z hZ
    rw [mod32] at s2
    have s3 := sim_then (fF := fun A => strip rows ry fnF top occ (k % 32) A)
      (fN := fun A => Hinge.strip y fnN top.toNat occ.toNat (k.toNat % 32) A) s2
      (fun A hA => by
        have := strip_sim hsz hy (hfn _ htop) (k % 32) occ A hA
        rwa [mod32] at this)
    exact s3
  · have s2 := strip_sim hsz hx (hfn _ htop) m occ B hB
    exact sim_then (fF := fun A => strip rows ry fnF top occ k A)
      (fN := fun A => Hinge.strip y fnN top.toNat occ.toNat k.toNat A) s2
      (fun A hA => strip_sim hsz hy (hfn _ htop) k occ A hA)

/-! ### Move lists -/

/-- The move `c` stands for the record `a`. -/
structure ArcAt (rows : ByteArray) (n : Nat) (c : UInt32) (a : Arc) : Prop where
  row : RowAt rows n (c % 8192 * 24) a.row
  shift : a.shift = (c / 8192 % 2 == 1)
  back : a.back = (c / 16384 % 2 == 1)

theorem maskOf_eq {rows : ByteArray} {n : Nat} {c : UInt32} {a : Arc} (h : ArcAt rows n c a)
    (js : Bool) (prev e m : UInt32) :
    (maskOf c js prev e m).toNat = Packed.mask a js prev.toNat e.toNat m.toNat := by
  simp only [maskOf, Packed.mask, h.shift, h.back, zero32, le32]
  repeat' split
  all_goals simp_all [UInt32.toNat_mod, UInt32.toNat_and]

/-- The entries from `p` on stand for the list. -/
def GroupsAt (rows mv : ByteArray) (n : Nat) : List Group → UInt32 → Prop
  | [], _ => True
  | .one x :: gs, p => rd16 mv (p+2) = 65535 ∧ ArcAt rows n (rd16 mv p) x ∧
      GroupsAt rows mv n gs (p+4)
  | .two x y :: gs, p => rd16 mv (p+2) ≠ 65535 ∧ ArcAt rows n (rd16 mv p) x ∧
      ArcAt rows n (rd16 mv (p+2)) y ∧ GroupsAt rows mv n gs (p+4)

theorem sweep_sim {sz n : Nat} (hsz : sz < 4294967296) {rows off mv auto : ByteArray} {nl : UInt32}
    {js : Bool} {fg nt : Nat} {g : Span} {fuel : Nat} {db : UInt32} {wide : Bool}
    {prev e m : UInt32} {occ : UInt64} {fnN : Hinge.Call}
    (hfn : ∀ t : UInt8, t ≤ 63 → CallSim sz n t
      (fun h d t z B' => loop rows off mv auto nl js fg nt g fuel (rd32 auto (db + 4*h)) d h t z B')
      fnN)
    {top : UInt8} (htop : top ≤ 63) (L : List Group) :
    ∀ (p : UInt32) (B : ByteArray), GroupsAt rows mv n L p → Good sz B →
    Sim sz (sweep rows off mv auto nl js fg nt g fuel db wide prev e m top occ L.length p B)
      (Hinge.sweep js wide prev.toNat e.toNat m.toNat top.toNat occ.toNat fnN L B) := by
  induction L with
  | nil =>
    intro p B _ hB
    rw [sweep]
    simp only [List.length_nil, ↓reduceDIte, Hinge.sweep]
    exact sim_refl hB
  | cons gr gs ih =>
    intro p B hL hB
    rw [sweep]
    cases gr with
    | one x =>
      obtain ⟨h1, ha, hg⟩ := hL
      simp only [List.length_cons, Nat.succ_ne_zero, ↓reduceDIte, h1, beq_self_eq_true, ite_true,
        Nat.add_sub_cancel, Hinge.sweep]
      have s := strip_sim hsz ha.row (hfn top htop) (maskOf (rd16 mv p) js prev e m) occ B hB
      rw [maskOf_eq ha] at s
      exact sim_then
        (fF := fun Z => sweep rows off mv auto nl js fg nt g fuel db wide prev e m top occ gs.length (p+4) Z)
        (fN := fun Z => Hinge.sweep js wide prev.toNat e.toNat m.toNat top.toNat occ.toNat fnN gs Z) s
        (fun Z hZ => ih (p+4) Z hg hZ)
    | two x y =>
      obtain ⟨h1, ha, hb, hg⟩ := hL
      have h1' : (rd16 mv (p+2) == 65535) = false := beq_eq_false_iff_ne.mpr h1
      simp only [List.length_cons, Nat.succ_ne_zero, ↓reduceDIte, h1', Bool.false_eq_true, ite_false,
        Nat.add_sub_cancel, Hinge.sweep]
      have s := visitPair_sim hsz ha.row hb.row hfn wide htop occ (maskOf (rd16 mv p) js prev e m)
        (maskOf (rd16 mv (p+2)) js prev e m) B hB
      rw [maskOf_eq ha, maskOf_eq hb] at s
      exact sim_then
        (fF := fun Z => sweep rows off mv auto nl js fg nt g fuel db wide prev e m top occ gs.length (p+4) Z)
        (fN := fun Z => Hinge.sweep js wide prev.toNat e.toNat m.toNat top.toNat occ.toNat fnN gs Z) s
        (fun Z hZ => ih (p+4) Z hg hZ)

/-! ### The diagram and the whole search -/

/-- The 56 bytes of line `i` stand for the record `l`. -/
structure LineAt (auto : ByteArray) (i : UInt32) (l : Line) : Prop where
  bad : (rd8 auto (i*56) != 0) = l.bad
  lm : (rd8 auto (i*56+1)).toNat = l.left.mask
  rm : (rd8 auto (i*56+2)).toNat = l.right.mask
  d : (rd32 auto (i*56+4)).toNat = l.d
  ld : ∀ h : UInt32, h.toNat < 6 → (rd32 auto (i*56+8 + 4*h)).toNat = l.left.dest[h.toNat]!
  rd : ∀ h : UInt32, h.toNat < 6 → (rd32 auto (i*56+32 + 4*h)).toNat = l.right.dest[h.toNat]!

/-- The list whose offsets are stored at `o` and `o+4`. -/
def SlotAt (rows off mv : ByteArray) (n : Nat) (o : UInt32) (L : List Group) : Prop :=
  ((rd32 off (o+4) - rd32 off o) / 4).toNat = L.length ∧ GroupsAt rows mv n L (rd32 off o)

/-- All tables stand for the records of the search of Fast7.Bulk. -/
structure Tabs (rows off mv auto : ByteArray) (nl : UInt32) (n : Nat) (lightF : Nat → Choices)
    (heavyF : Nat → Nat → Pack) (code : Array Line) : Prop where
  line : ∀ i : UInt32, i < nl → LineAt auto i code[i.toNat]!
  out : ∀ i : UInt32, ¬ i < nl → code.size ≤ i.toNat
  s0 : ∀ q : UInt32, q.toNat < n → SlotAt rows off mv n ((q*10+0)*4) (lightF q.toNat).full
  s1 : ∀ q : UInt32, q.toNat < n → SlotAt rows off mv n ((q*10+1)*4) (lightF q.toNat).primary
  s2 : ∀ q : UInt32, q.toNat < n → SlotAt rows off mv n ((q*10+2)*4) (lightF q.toNat).multiple
  s3 : ∀ q : UInt32, q.toNat < n → SlotAt rows off mv n ((q*10+3)*4) (lightF q.toNat).loose
  s4 : ∀ q : UInt32, q.toNat < n → SlotAt rows off mv n ((q*10+4)*4) (heavyF q.toNat 0).any
  s5 : ∀ q : UInt32, q.toNat < n → SlotAt rows off mv n ((q*10+(4+1))*4) (heavyF q.toNat 0).short
  s6 : ∀ q : UInt32, q.toNat < n → SlotAt rows off mv n ((q*10+6)*4) (heavyF q.toNat 3).any
  s7 : ∀ q : UInt32, q.toNat < n → SlotAt rows off mv n ((q*10+(6+1))*4) (heavyF q.toNat 3).short
  s8 : ∀ q : UInt32, q.toNat < n → SlotAt rows off mv n ((q*10+8)*4) (heavyF q.toNat 5).any
  s9 : ∀ q : UInt32, q.toNat < n → SlotAt rows off mv n ((q*10+(8+1))*4) (heavyF q.toNat 5).short

theorem light_slot {rows off mv auto : ByteArray} {nl : UInt32} {n : Nat} {lightF : Nat → Choices}
    {heavyF : Nat → Nat → Pack} {code : Array Line} (T : Tabs rows off mv auto nl n lightF heavyF code)
    {q : UInt32} (hq : q.toNat < n) (prev m : UInt32) :
    SlotAt rows off mv n ((q*10 + lightSlot prev m)*4) (Flash.choose (lightF q.toNat) prev.toNat m.toNat) := by
  have h23 : ((m &&& 23) == 0) = ((m.toNat &&& 23) == 0) := by
    rw [beq32]; simp [UInt32.toNat_and]
  have h2 : (m % 2 == 0) = (m.toNat % 2 == 0) := by
    rw [beq32]; simp [UInt32.toNat_mod]
  have h32 : (m == 32) = (m.toNat == 32) := by rw [beq32]; rfl
  simp only [lightSlot, Flash.choose, zero32, le4, h23, h2, h32]
  split
  · exact T.s0 q hq
  split
  · exact T.s1 q hq
  split
  · exact T.s2 q hq
  · exact T.s3 q hq

theorem heavy_slot {rows off mv auto : ByteArray} {nl : UInt32} {n : Nat} {lightF : Nat → Choices}
    {heavyF : Nat → Nat → Pack} {code : Array Line} (T : Tabs rows off mv auto nl n lightF heavyF code)
    {q : UInt32} (hq : q.toNat < n) (prev : UInt32) :
    SlotAt rows off mv n ((q*10 + heavySlot prev)*4) (heavyF q.toNat (mode prev.toNat)).any ∧
    SlotAt rows off mv n ((q*10 + (heavySlot prev + 1))*4) (heavyF q.toNat (mode prev.toNat)).short := by
  have h2 : (prev == 2) = (prev.toNat == 2) := by rw [beq32]; rfl
  simp only [heavySlot, mode, zero32, le4p, h2]
  split
  · exact ⟨T.s4 q hq, T.s5 q hq⟩
  split
  · exact ⟨T.s6 q hq, T.s7 q hq⟩
  · exact ⟨T.s8 q hq, T.s9 q hq⟩

theorem body_sim {sz : Nat} {lF lN hF hN sF sN : ByteArray → ByteArray} (cl cu cs : Bool)
    (hl : ∀ B, Good sz B → Sim sz (lF B) (lN B)) (hh : ∀ B, Good sz B → Sim sz (hF B) (hN B))
    (hs : ∀ B, Good sz B → Sim sz (sF B) (sN B)) {B : ByteArray} (hB : Good sz B) :
    Sim sz
      (if (if cl then lF B else B).size == 0 then (if cl then lF B else B)
        else if cu then
          (if (hF (if cl then lF B else B)).size == 0 then hF (if cl then lF B else B)
            else if cs then sF (hF (if cl then lF B else B)) else hF (if cl then lF B else B))
        else (if cl then lF B else B))
      (if (if cl then lN B else B).size == 0 then (if cl then lN B else B)
        else if cu then
          (if (hN (if cl then lN B else B)).size == 0 then hN (if cl then lN B else B)
            else if cs then sN (hN (if cl then lN B else B)) else hN (if cl then lN B else B))
        else (if cl then lN B else B)) := by
  have h1 : Sim sz (if cl then lF B else B) (if cl then lN B else B) := by
    cases cl
    · exact sim_refl hB
    · exact hl B hB
  refine sim_then (fF := fun B1 => if cu then
      (if (hF B1).size == 0 then hF B1 else if cs then sF (hF B1) else hF B1) else B1)
    (fN := fun B1 => if cu then
      (if (hN B1).size == 0 then hN B1 else if cs then sN (hN B1) else hN B1) else B1) h1
    (fun B1 hB1 => ?_)
  cases cu
  · exact sim_refl hB1
  · refine sim_then (fF := fun X => if cs then sF X else X) (fN := fun X => if cs then sN X else X)
      (hh B1 hB1) (fun X hX => ?_)
    cases cs
    · exact sim_refl hX
    · exact hs X hX

theorem loop_sim {sz n : Nat} (hsz : sz < 4294967296) {rows off mv auto : ByteArray} {nl : UInt32}
    {lightF : Nat → Choices} {heavyF : Nat → Nat → Pack} {code : Array Line}
    (T : Tabs rows off mv auto nl n lightF heavyF code) (js : Bool) (fg nt : Nat) (g : Span)
    (fuel0 : Nat) :
    ∀ (i q prev : UInt32) (top : UInt8) (occ : UInt64) (B : ByteArray),
      q.toNat < n → top ≤ 63 → Good sz B →
      Sim sz (loop rows off mv auto nl js fg nt g fuel0 i q prev top occ B)
        (Bulk.loop (fun q p m => Flash.choose (lightF q) p m) (fun q p => heavyF q (mode p)) code js fg nt g
          fuel0 i.toNat q.toNat prev.toNat top.toNat occ.toNat B) := by
  induction fuel0 with
  | zero =>
    intro i q prev top occ B _ _ _
    rw [loop]
    simp only [↓reduceDIte, Bulk.loop]
    exact ⟨rfl, .inl rfl⟩
  | succ fuel ih =>
    intro i q prev top occ B hq htop hB
    rw [loop]
    simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, Bulk.loop]
    by_cases hi : i < nl
    · have L := T.line i hi
      simp only [hi, ite_true, L.bad, L.d]
      split
      · exact ⟨rfl, .inl rfl⟩
      split
      · have ham : (if prev == 1 then (0:UInt32) else rd8 auto (i*56+1) &&& 47).toNat =
            (screen prev.toNat code[i.toNat]!.left).mask := by
          have h1 : (prev == 1) = (prev.toNat == 1) := by rw [beq32]; rfl
          simp only [screen, h1]
          split
          · rfl
          · simp [UInt32.toNat_and, L.lm]
        have hdl : (screen prev.toNat code[i.toNat]!.left).dest = code[i.toNat]!.left.dest := rfl
        have hum := L.rm
        generalize (if prev == 1 then (0:UInt32) else rd8 auto (i*56+1) &&& 47) = am at ham ⊢
        generalize rd8 auto (i*56+2) = um at hum ⊢
        simp only [← ham, ← hum, hdl, Braid.paid, nz32, and23]
        obtain ⟨hlen, hgr⟩ := light_slot T hq prev am
        obtain ⟨⟨hlen1, hgr1⟩, ⟨hlen2, hgr2⟩⟩ := heavy_slot T hq prev
        have fl : ∀ t : UInt8, t ≤ 63 → CallSim sz n t
            (fun h d t z B' => loop rows off mv auto nl js fg nt g fuel (rd32 auto (i*56+8 + 4*h)) d h t z B')
            (fun h e t z B' => Bulk.loop (fun q p m => Flash.choose (lightF q) p m)
              (fun q p => heavyF q (mode p)) code js fg nt g fuel code[i.toNat]!.left.dest[h]! e h t z B') := by
          intro t ht h d z B' hh hd hB'
          have := ih (rd32 auto (i*56+8 + 4*h)) d h t z B' hd ht hB'
          rw [L.ld h hh] at this
          exact this
        have fr : ∀ t : UInt8, t ≤ 63 → CallSim sz n t
            (fun h d t z B' => loop rows off mv auto nl js fg nt g fuel (rd32 auto (i*56+32 + 4*h)) d h t z B')
            (fun h e t z B' => Bulk.loop (fun q p m => Flash.choose (lightF q) p m)
              (fun q p => heavyF q (mode p)) code js fg nt g fuel code[i.toNat]!.right.dest[h]! e h t z B') := by
          intro t ht h d z B' hh hd hB'
          have := ih (rd32 auto (i*56+32 + 4*h)) d h t z B' hd ht hB'
          rw [L.rd h hh] at this
          exact this
        rw [hlen, hlen1, hlen2]
        refine body_sim (am.toNat != 0) (um.toNat != 0) (um.toNat &&& 23 != 0)
          (fun B0 hB0 => sweep_sim hsz fl htop _ _ B0 hgr hB0)
          (fun B0 hB0 => sweep_sim hsz fr htop _ _ B0 hgr1 hB0)
          (fun B0 hB0 => ?_) hB
        have := sweep_sim hsz (wide := fuel != fg + 1) (prev := prev) (e := 1) (m := um &&& 23) (occ := occ)
          fr htop _ _ B0 hgr2 hB0
        rw [and23] at this
        exact this
      · exact sim_refl hB
    · have hd : code[i.toNat]! = default := getElem!_neg code i.toNat (Nat.not_lt.mpr (T.out i hi))
      have d1 : (default : Line).bad = false := rfl
      have d2 : (default : Line).left.mask = 0 := rfl
      have d3 : (default : Line).right.mask = 0 := rfl
      have d4 : ∀ p : Nat, (screen p (default : Line).left).mask = 0 := by
        intro p; simp [screen, d2]
      have e0 : ((0:Nat) != 0) = false := rfl
      simp only [hi, ite_false, hd, d1, d3, d4, e0, Bool.false_eq_true]
      repeat' split
      all_goals exact sim_refl hB

/-! ### What the comparisons give -/

theorem rowAt_spec {rows : ByteArray} {n : Nat} {r : UInt32} {x : Row}
    (h : rowAt rows n r x = true) : RowAt rows n r x := by
  simp only [rowAt, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  constructor <;> simp only [h]

theorem arcAt_spec {rows : ByteArray} {n : Nat} {c : UInt32} {a : Arc}
    (h : arcAt rows n c a = true) : ArcAt rows n c a := by
  simp only [arcAt, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨rowAt_spec h.1.1, h.1.2, h.2⟩

theorem groupsAt_spec {rows mv : ByteArray} {n : Nat} (L : List Group) :
    ∀ p : UInt32, groupsAt rows mv n L p = true → GroupsAt rows mv n L p := by
  induction L with
  | nil => intro p _; trivial
  | cons gr gs ih =>
    intro p h
    cases gr with
    | one x =>
      simp only [groupsAt, Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨h.1.1, arcAt_spec h.1.2, ih _ h.2⟩
    | two x y =>
      simp only [groupsAt, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      exact ⟨h.1.1.1, arcAt_spec h.1.1.2, arcAt_spec h.1.2, ih _ h.2⟩

theorem slotAt_spec {rows off mv : ByteArray} {n : Nat} {o : UInt32} {L : List Group}
    (h : slotAt rows off mv n o L = true) : SlotAt rows off mv n o L := by
  simp only [slotAt, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1, groupsAt_spec L _ h.2⟩

theorem destAt_spec {auto : ByteArray} {db : UInt32} {dest : Array Nat}
    (h : destAt auto db dest = true) :
    ∀ k : UInt32, k.toNat < 6 → (rd32 auto (db + 4*k)).toNat = dest[k.toNat]! := by
  simp only [destAt, Bool.and_eq_true, beq_iff_eq, Array.getD_eq_getD_getElem?] at h
  intro k hk
  rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
  have hc : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 ∨ k.toNat = 4 ∨ k.toNat = 5 := by
    omega
  rcases hc with hc | hc | hc | hc | hc | hc
  · have : k = 0 := UInt32.toNat_inj.mp hc
    subst this; exact h.1.1.1.1.1
  · have : k = 1 := UInt32.toNat_inj.mp hc
    subst this; exact h.1.1.1.1.2
  · have : k = 2 := UInt32.toNat_inj.mp hc
    subst this; exact h.1.1.1.2
  · have : k = 3 := UInt32.toNat_inj.mp hc
    subst this; exact h.1.1.2
  · have : k = 4 := UInt32.toNat_inj.mp hc
    subst this; exact h.1.2
  · have : k = 5 := UInt32.toNat_inj.mp hc
    subst this; exact h.2

theorem lineAt_spec {auto : ByteArray} {i : UInt32} {l : Line}
    (h : lineAt auto i l = true) : LineAt auto i l := by
  simp only [lineAt, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, destAt_spec h.1.2, destAt_spec h.2⟩

theorem smallTo_spec {B : ByteArray} (k : Nat) (h : smallTo B k = true) :
    ∀ i, i < k → B.get! i < 64 := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [smallTo, Bool.and_eq_true, decide_eq_true_eq] at h
    intro i hi
    by_cases hk : i = k
    · subst hk; exact h.1
    · exact ih h.2 i (by omega)

theorem marksOk_spec {B : ByteArray} {sz : Nat} (h : marksOk B sz = true) : Good sz B := by
  simp only [marksOk, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1, fun i => ?_⟩
  by_cases hi : i < sz
  · exact smallTo_spec sz h.2 i hi
  · have h2 : ¬ i < B.data.size := by rw [← h.1] at hi; exact hi
    show B.data[i]! < 64
    rw [getElem!_neg B.data i h2]
    decide

theorem tabs_of {rows off mv auto : ByteArray} {n : Nat} {lightF : Nat → Choices}
    {heavyF : Nat → Nat → Pack} {code : Array Line} (hcs : code.size < 4294967296)
    (hm : movesAt rows off mv n (Flash.fill n lightF) (Braid.fillPlans n heavyF) = true)
    (hl : linesAt auto code = true) :
    Tabs rows off mv auto code.size.toUInt32 n lightF heavyF code := by
  have hnl : ∀ i : UInt32, i < code.size.toUInt32 ↔ i.toNat < code.size := by
    intro i
    rw [UInt32.lt_iff_toNat_lt]
    simp [Nat.toUInt32, Nat.mod_eq_of_lt hcs]
  have hs : ∀ q : UInt32, q.toNat < n →
      SlotAt rows off mv n ((q*10+0)*4) (lightF q.toNat).full ∧
      SlotAt rows off mv n ((q*10+1)*4) (lightF q.toNat).primary ∧
      SlotAt rows off mv n ((q*10+2)*4) (lightF q.toNat).multiple ∧
      SlotAt rows off mv n ((q*10+3)*4) (lightF q.toNat).loose ∧
      SlotAt rows off mv n ((q*10+4)*4) (heavyF q.toNat 0).any ∧
      SlotAt rows off mv n ((q*10+(4+1))*4) (heavyF q.toNat 0).short ∧
      SlotAt rows off mv n ((q*10+6)*4) (heavyF q.toNat 3).any ∧
      SlotAt rows off mv n ((q*10+(6+1))*4) (heavyF q.toNat 3).short ∧
      SlotAt rows off mv n ((q*10+8)*4) (heavyF q.toNat 5).any ∧
      SlotAt rows off mv n ((q*10+(8+1))*4) (heavyF q.toNat 5).short := by
    intro q hq
    have h := List.all_eq_true.mp hm q.toNat (List.mem_range.mpr hq)
    simp only [Flash.fill, Braid.fillPlans, Array.size_ofFn, hq, ↓reduceDIte, Array.getElem_ofFn,
      ofNat_toNat32, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩ := h
    exact ⟨slotAt_spec a0, slotAt_spec a1, slotAt_spec a2, slotAt_spec a3, slotAt_spec a4,
      slotAt_spec a5, slotAt_spec a6, slotAt_spec a7, slotAt_spec a8, slotAt_spec a9⟩
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun q hq => (hs q hq).1, fun q hq => (hs q hq).2.1,
    fun q hq => (hs q hq).2.2.1, fun q hq => (hs q hq).2.2.2.1, fun q hq => (hs q hq).2.2.2.2.1,
    fun q hq => (hs q hq).2.2.2.2.2.1, fun q hq => (hs q hq).2.2.2.2.2.2.1,
    fun q hq => (hs q hq).2.2.2.2.2.2.2.1, fun q hq => (hs q hq).2.2.2.2.2.2.2.2.1,
    fun q hq => (hs q hq).2.2.2.2.2.2.2.2.2⟩
  · have h := List.all_eq_true.mp hl i.toNat (List.mem_range.mpr ((hnl i).mp hi))
    rw [ofNat_toNat32] at h
    exact lineAt_spec h
  · exact Nat.not_lt.mp (fun k => hi ((hnl i).mpr k))

/-! ### The equality -/

theorem light_fn (n : Nat) (f : Nat → Choices) :
    (fun q p m => if h : q < (Flash.fill n f).size then Flash.choose (Flash.fill n f)[q] p m
      else Flash.choose (f q) p m) = fun q p m => Flash.choose (f q) p m := by
  funext q p m
  split
  · simp [Flash.fill]
  · rfl

theorem heavy_fn (n : Nat) (f : Nat → Nat → Pack) :
    (fun q p => if h : q < (Braid.fillPlans n f).size then
        if p == 0 || p == 2 then (Braid.fillPlans n f)[q].long
        else if p ≤ 4 then (Braid.fillPlans n f)[q].split else (Braid.fillPlans n f)[q].raw
      else f q (mode p)) = fun q p => f q (mode p) := by
  funext q p
  split
  · simp only [Braid.fillPlans, Array.getElem_ofFn, mode]
    split
    · rfl
    · split <;> rfl
  · rfl

theorem enter_eq {n : Nat} (hn : n < 4294967296) {rows off mv auto : ByteArray} {nl : UInt32}
    {lightF : Nat → Choices} {heavyF : Nat → Nat → Pack} {code : Array Line}
    (T : Tabs rows off mv auto nl n lightF heavyF code)
    {light : Nat → Nat → Nat → List Group} {heavy : Nat → Nat → Pack}
    (hl : light = fun q p m => Flash.choose (lightF q) p m) (hh : heavy = fun q p => heavyF q (mode p))
    (js : Bool) (fg nt : Nat) (g : Span) (fuel h e : Nat) (B : ByteArray) :
    enter rows off mv auto nl light heavy code js fg nt g fuel n h e B =
      Bulk.loop light heavy code js fg nt g fuel h e h 2 0 B := by
  unfold enter
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    have eh : h.toUInt32.toNat = h := by simp [Nat.toUInt32, Nat.mod_eq_of_lt h1]
    have ee : e.toUInt32.toNat = e := by
      simp [Nat.toUInt32, Nat.mod_eq_of_lt (Nat.lt_trans h2 hn)]
    have s := (loop_sim hn T js fg nt g fuel h.toUInt32 e.toUInt32 h.toUInt32 2 0 B
      (by rw [ee]; exact h2) (by decide) (marksOk_spec h3)).1
    rw [s, eh, ee, hl, hh]
    rfl
  · rfl

theorem launch_eq (code : Array Line) (js : Bool) (fuel ds nt pa pb : Nat) :
    launch code js fuel ds nt pa pb = Bulk.launch code js fuel ds nt pa pb := by
  simp only [launch, Bulk.launch, Bulk.unit]
  generalize PS.permCodes 7 7 = jl
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
    have T := tabs_of h2 h3 h4
    refine congrArg (fun f => (PS.walk _ _ f 6 _ _).size == 0)
      (funext fun h => funext fun e => funext fun B => ?_)
    rw [enter_eq h1 T (light_fn _ _) (heavy_fn _ _) js _ nt _ fuel h e B]
    rfl
  · rfl

/-- The table search gives the answer of `Bulk.peak`. -/
theorem peak_eq (C : Scale) (caps : List (List Nat)) (s lo hi : Nat) (js : Bool)
    (q cap fuel ds nt pa pb : Nat) :
    peak C caps s lo hi js q cap fuel ds nt pa pb =
      Bulk.peak C caps s lo hi js q cap fuel ds nt pa pb := by
  simp only [peak, Bulk.peak, launch_eq]

end SuperpermLowerBounds.Seven.Ports.Swift
