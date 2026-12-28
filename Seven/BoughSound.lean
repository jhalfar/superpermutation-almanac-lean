import Seven.BoughGo
import Seven.TiltReady
import Seven.CanopySound

namespace SuperpermLowerBounds.SeedJ16.Bough
open FastK16 (baGetU16 u32_sub_one_lt)
set_option maxHeartbeats 3200000

def tailRows (ctx : SeedJ16Ctx) (visit : UInt32 → UInt32 → UInt32 → ByteArray → ByteArray) (pm : UInt8) :
    Nat → UInt32 → UInt32 → UInt32 → ByteArray → ByteArray
  | 0, _ => fun _ _ M => M
  | n+1,D => leg ctx visit pm (UInt32.ofNat n) D (baGetU16 ctx.ciBA D.toUSize)
      (tailRows ctx visit pm n (baGetU16 ctx.nxtBA D.toUSize))

theorem tail_ok (ctx : SeedJ16Ctx) (visit : UInt32 → UInt32 → UInt32 → ByteArray → ByteArray)
    (pm : UInt8) (n : Nat) (D : UInt32) (hn : n ≤ 6) :
    tailRows ctx visit pm n D = fun mk du M => walkJFast ctx visit pm (UInt32.ofNat n) mk du D M := by
  induction n generalizing D
  · funext mk du M
    rw [walkJFast]
    rfl
  rename_i n ih
  have pos : UInt32.ofNat (n+1) > 0 := by
    change 0 < (UInt32.ofNat (n+1)).toNat
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega
  have down : UInt32.ofNat (n+1) - 1 = UInt32.ofNat n := by
    rw [UInt32.ofNat_add]
    exact UInt32.add_sub_cancel _ _
  rw [tailRows,ih _ (by omega)]
  funext mk du M
  conv =>
    rhs
    rw [walkJFast,dite_eq_left pos]
  simp only [down]
  rfl

theorem six (ctx : SeedJ16Ctx) (visit : UInt32 → UInt32 → UInt32 → ByteArray → ByteArray)
    (pm : UInt8) (mk du D : UInt32) (M : ByteArray) :
    sweep ctx visit pm (record ctx D) mk du D M = walkJFast ctx visit pm 6 mk du D M := by
  change tailRows ctx visit pm 6 D mk du M = _
  rw [tail_ok _ _ _ _ _ (by decide)]
  rfl

theorem fetch_eq (ctx : SeedJ16Ctx) (d : UInt32) : fetch ctx (book ctx) d = record ctx d := by
  unfold fetch book
  split
  · simp only [Array.getElem_ofFn,UInt32.ofNat_toNat]
  · rfl

theorem go_eq (ctx : SeedJ16Ctx) (tabs : Summit.Tables) (tab : Summit.Table)
    (a0 a1 a2 a3 prev fuel : UInt32) :
    go ctx (book ctx) tabs tab a0 a1 a2 a3 prev fuel = Canopy.go ctx tabs tab a0 a1 a2 a3 prev fuel := by
  induction fuel using WellFounded.induction (InvImage.wf UInt32.toNat Nat.lt_wfRel.wf)
    generalizing tab a0 a1 a2 a3 prev
  rename_i fuel ih
  funext st am pMM M
  rw [Canopy.go,go]
  by_cases hf : fuel > 0
  · have hrec := ih (fuel - 1) (u32_sub_one_lt hf)
    simp only [dite_eq_left hf,hrec,fetch_eq,six]
    rfl
  · simp only [dite_eq_right hf]

theorem part_eq (bj : BuiltJoint) : runJointPart bj = Canopy.runJointPart bj := by
  funext tp
  simp only [runJointPart,Canopy.runJointPart,go_eq]

theorem search_eq : jSearch = Fuse.jSearch := by
  rw [← Canopy.search_eq]
  funext caps PRl specs R V W bm fuel gs js pa pb
  simp only [jSearch, Canopy.jSearch, part_eq]

end SuperpermLowerBounds.SeedJ16.Bough
