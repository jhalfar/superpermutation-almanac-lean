import Seven.SplicePath
import Seven.RideKeep

namespace SuperpermLowerBounds.Seven.Splice
open PS (TRow encB)
open S (PermW)
open FastSound (encB_lt permCodes7_length_le)
open J16 (Q dq)

variable {qs : List Q}

theorem separate {v a : List ℕ} (hv : PermW 7 v) (ha : PermW 7 a) (hne : v ≠ a) :
    UInt32.ofNat (encB 7 v) ≠ UInt32.ofNat (encB 7 a) := by
  intro same
  have h := congrArg UInt32.toNat same
  have num := permCodes7_length_le
  rw [UInt32.toNat_ofNat', UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by have := encB_lt hv; omega), Nat.mod_eq_of_lt (by have := encB_lt ha; omega)] at h
  apply hne
  exact S.code_inj _ _ (by rw [hv.2.1,ha.2.1]) (hv.lt16 (by decide)) (ha.lt16 (by decide)) ((List.idxOf_inj (PS.mem_perm (by decide) hv)).mp h)

theorem keep {i r e : ℕ} {a b c d last v : List ℕ} {R : Row} {Y : List TRow}
    (h : Ready qs i r a b c d last ((e,v::R) :: Y))
    (hv : PermW 7 v) (he : e < 2) (hr : r < 2^32) {pred mk : UInt32}
    (hn : PermW 7 a → pred = UInt32.ofNat (encB 7 (K16.tau2 7 a)))
    (nz : ¬ (mk == 0) = true) :
    ¬ ((UInt32.ofNat (encB 7 v) ==
      (if UInt32.ofNat (J15.kdF (qs.map Prod.fst) i) != 0 && 5 ≤ UInt32.ofNat r then pred else 9999)) ||
      mk == 0) = true := by
  intro bad
  rcases Bool.or_eq_true_iff.mp bad with same | none
  · have eq := eq_of_beq same
    split at eq
    · rename_i ok
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at ok
      have openPiece : (qs.getD i dq).1.1 ≠ 0 := by
        intro zero
        rw [J15.kdF, J16.getD_map' Prod.fst (d:=dq) (d':=(0,0,0)) rfl, zero] at ok
        exact ok.1 rfl
      have enough := UInt32.le_iff_toNat_le.mp ok.2
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hr] at enough
      obtain ⟨ha,hne⟩ := h.1 he openPiece enough
      rw [hn ha] at eq
      exact separate hv (K16.permW_tau2 (by decide) ha) hne eq
    have hcode := congrArg UInt32.toNat eq
    have lt := encB_lt hv
    have num := permCodes7_length_le
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hcode
    change encB 7 v = 9999 at hcode
    omega
  exact nz none

end SuperpermLowerBounds.Seven.Splice
