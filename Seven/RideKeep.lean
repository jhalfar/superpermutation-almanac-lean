import Seven.JointSweep
import Seven.Ride
import LowerBounds.MeritJ16Sound

namespace SuperpermLowerBounds.MeritJ16.Ride
open S (PermW)
open PS (TRow permCodes ciTab nxtTab encB)
open J15 (kdF)
open J16 (Q dq)
open FastK16 (baGetU16)
open FastSound MeritJ16Sound Seven.JointSlide

variable {caps : List (List ℕ)} {PRl : List ℕ} {qs : List Q} {R : J16.Rules}
  {W bm : ℕ} {gs : List (ℕ × ℕ × ℕ)} {js : Bool} {tp : ℕ} {ctx : MeritJ16Ctx}

theorem step (hvc : ValidJCtx caps PRl qs R W bm gs js tp ctx)
    {w : List ℕ} (hw : PermW 7 w) :
    baGetU16 ctx.nxtBA (UInt32.ofNat (encB 7 w)).toUSize =
      UInt32.ofNat (encB 7 (K16.tau2 7 w)) := by
  have hEnc := PS.encB_enc 7 (by omega) (by omega)
  rw [hvc.hnxtBA hw, hEnc.nxt_eq _ (K16.tau2 7 _) hw rfl]

theorem rot_of_equal (hvc : ValidJCtx caps PRl qs R W bm gs js tp ctx)
    {last v : List ℕ} (hlast : PermW 7 last) (hv : PermW 7 v)
    (h : baGetU16 ctx.ciBA (UInt32.ofNat (encB 7 last)).toUSize =
      backClass ctx (UInt32.ofNat (encB 7 v))) :
    last ~r Seven.Ports.back v := by
  have hEnc := PS.encB_enc 7 (by omega) (by omega)
  have hb := (Seven.Ports.enc_back hEnc hv).1
  have h1 := K16.permW_tau2 (by omega) hv
  have h2 := K16.permW_tau2 (by omega) h1
  have h3 := K16.permW_tau2 (by omega) h2
  have h4 := K16.permW_tau2 (by omega) h3
  unfold backClass at h
  dsimp only at h
  rw [step hvc hv, step hvc h1, step hvc h2, step hvc h3, step hvc h4] at h
  rw [hvc.hciBA hlast, hvc.hciBA hb] at h
  apply hEnc.ci_inj _ _ hlast hb
  have := congrArg UInt32.toNat h
  have bound := permCodes7_length_le
  rw [UInt32.toNat_ofNat', UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by have := ciTab_lt (encB_lt hlast); omega), Nat.mod_eq_of_lt (by have := ciTab_lt (encB_lt hb); omega)] at this
  exact this

theorem mask55 {mk : UInt32} {j : ℕ} (hj : j ≤ 5) (hne : j ≠ 3)
    (h : (mk.toNat >>> j) % 2 = 1) : ((mk &&& 55).toNat >>> j) % 2 = 1 := by
  have h1 : mk.toNat.testBit j = true := by
    simpa only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, ← Nat.shiftRight_eq_div_pow] using h
  have h2 : (55 : ℕ).testBit j = true := by
    interval_cases j <;> first | decide | contradiction
  have h3 : ((mk &&& 55).toNat).testBit j = true := by
    rw [UInt32.toNat_and, Nat.testBit_and, h1]
    exact h2
  simpa only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, ← Nat.shiftRight_eq_div_pow] using h3

theorem keep (hvc : ValidJCtx caps PRl qs R W bm gs js tp ctx)
    {i : ℕ} {prev mk : UInt32} {last v : List ℕ} {R0 : List (List ℕ)} {rest : List TRow}
    (hi : i < qs.length) (hlast : PermW 7 last) (hv : PermW 7 v)
    (h : Valid qs i prev.toNat last ((0,v::R0) :: rest))
    (bit : (mk.toNat >>> R0.length) % 2 = 1) (bound : R0.length ≤ 5) :
    ((trim ctx prev (UInt32.ofNat i) (UInt32.ofNat (encB 7 last))
      (UInt32.ofNat (encB 7 v)) mk).toNat >>> R0.length) % 2 = 1 := by
  unfold trim
  split
  · exact bit
  rename_i hkd
  have h0 : (qs.getD i dq).1.1 ≠ 0 := by
    intro hzero
    rw [hvc.hkd i hi, kdF, J16.getD_map' Prod.fst (d:=dq) (d':=(0,0,0)) rfl, hzero] at hkd
    exact hkd rfl
  obtain ⟨hne,hban⟩ := h.1 h0 rfl
  split
  · rename_i h1
    exact (hne (congrArg UInt32.toNat (eq_of_beq h1))).elim
  split
  · rename_i hb
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
    have hr := rot_of_equal hvc hlast hv hb.2
    have he := hban (UInt32.le_iff_toNat_le.mp hb.1)
    split
    · rename_i hz
      exact (he (.inl (congrArg UInt32.toNat (eq_of_beq hz))) hr).elim
    exact mask55 bound (fun bad => he (.inr bad) hr) bit
  exact bit

theorem advance {i prev e : ℕ} {last v : List ℕ} {R0 : List (List ℕ)} {rest : List TRow}
    (h : Valid qs i prev last ((e,v::R0) :: rest)) :
    Valid qs (if e < 2 then i else i+1) (UInt32.ofNat (6-1-R0.length)).toNat
      ((v::R0).getLast (List.cons_ne_nil _ _)) rest := by
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hlen : 6-1-R0.length = 6-(v::R0).length := by simp only [List.length_cons]; omega
  rw [hlen]
  exact h.2

theorem start {V : ℤ} {q : Q} {qpost : List Q} {Post : List (List TRow)}
    {B e : ℕ} {v : List ℕ} {R1 : List (List ℕ)} {S1 : List TRow}
    (M : J16.MinAtV 7 qs V W B [] [] q ((e,v::R1) :: S1) qpost Post) :
    Valid qs 0 (UInt32.ofNat (6-1-R1.length)).toNat
      ((v::R1).getLast (List.cons_ne_nil _ _)) (S1 ++ J15.flatJ Post) := by
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hlen : 6-1-R1.length = 6-(v::R1).length := by simp only [List.length_cons]; omega
  rw [hlen]
  exact Seven.JointSlide.allPieces M (List.cons_ne_nil _ _)

end SuperpermLowerBounds.MeritJ16.Ride
