import Seven.Cedar
import Seven.HopsSound

namespace SuperpermLowerBounds.MeritJ16.Cedar
open FastK16 (baGetU16 u32_sub_one_lt)
set_option maxHeartbeats 3200000

def tailRows (ctx : MeritJ16Ctx) (visit : UInt32 → UInt32 → UInt32 → ByteArray → ByteArray) (pm : UInt8) :
    Nat → UInt32 → UInt32 → UInt32 → ByteArray → ByteArray
  | 0, _ => fun _ _ M => M
  | n+1,D => leg ctx visit pm (UInt32.ofNat n) D (baGetU16 ctx.ciBA D.toUSize)
      (tailRows ctx visit pm n (baGetU16 ctx.nxtBA D.toUSize))

theorem tail_ok (ctx : MeritJ16Ctx) (visit : UInt32 → UInt32 → UInt32 → ByteArray → ByteArray)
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

theorem six (ctx : MeritJ16Ctx) (visit : UInt32 → UInt32 → UInt32 → ByteArray → ByteArray)
    (pm : UInt8) (mk du D : UInt32) (M : ByteArray) :
    sweep ctx visit pm (record ctx D) mk du D M = walkJFast ctx visit pm 6 mk du D M := by
  change tailRows ctx visit pm 6 D mk du M = _
  rw [tail_ok _ _ _ _ _ (by decide)]
  rfl

theorem fetch_eq (ctx : MeritJ16Ctx) (d : UInt32) : fetch ctx (book ctx) d = record ctx d := by
  unfold fetch book
  split
  · simp only [Array.getElem_ofFn,UInt32.ofNat_toNat]
  · rfl

end SuperpermLowerBounds.MeritJ16.Cedar
