import Auto.Sound
import Cert.PStmtC
import Cert.RingSpec

/-!
# The ring search from the constants

The rule of FR: rows with links of weight 3 only, `keep r d` as long as the sequence may go on, and `badR r d` at a
sequence that would be found if it closes, that is, if the start word (code `0`) follows its last word by a link of weight 3.
A table entry `leafR k q` answers `false` at once if `k ≥ 64` (the label has `badR`) and the start word is a light successor
of `q`; otherwise it asks the light successors with the mask `k % 64`. No junction is left out here (`js = false`): the
filter of the chains is not proved for rings. `SndR` is the soundness of a state, `pstmt_of_auto` the whole search,
`ringCapT_of_auto` the ring cap.
-/

namespace SuperpermLowerBounds
namespace Auto

open S (PermW WLink DoorEq)
open PS (TRow PCont LinkK encB RuleAlong noRule PStmt RingCapT SeqCapLt)
open Cert

/-- The entry of word `q`: `k % 64` is the mask of the light successors, `k ≥ 64` asks for the closing link. -/
noncomputable def leafR (k q : ℕ) : L6 := fun c0 c1 c2 c3 c4 c5 B =>
  @Bool.rec (fun _ => Bool)
    (succS (pick c0 c1 c2 c3 c4 c5) B false (wrecT q % 1024) (k % 64) 6 (wrecT q / 1024)) false
    (and' (Nat.ble 64 k) (slotHas 0 6 (wrecT q / 1024)))

section Rule

variable (badR keep : ℕ → ℕ → ℕ → Bool)

/-- What is asked of the rows behind a sequence. -/
def HypR (last : List ℕ) (used : List (List ℕ)) (B : ℕ) (rest : List TRow) : Prop :=
  PermW 7 last ∧ (∀ u ∈ used, PermW 7 u) ∧ MInvN (encB 7) crk2 B used ∧ PCont 7 last used rest

/-- The state `a` is sound for `r` rows and `d` holes. -/
def SndR (r d : ℕ) (a : N) : Prop :=
  ∀ last used B rest, HypR last used B rest →
    RuleAlong 7 false noRule badR keep noRule noRule 0 r d last rest → a (encB 7 last) B = false

variable {badR keep}

/-- The first row behind a sequence along which the rule holds is a light one, and `keep` holds. -/
theorem along_cons {r d : ℕ} {last : List ℕ} {kd : ℕ} {v : List ℕ} {R : List (List ℕ)} {rest : List TRow}
    (h : RuleAlong 7 false noRule badR keep noRule noRule 0 r d last ((kd, v :: R) :: rest)) :
    kd = 0 ∧ keep 0 r d = true ∧ RuleAlong 7 false noRule badR keep noRule noRule 0 (r + 1) (d + (5 - R.length))
      ((v :: R).getLast (List.cons_ne_nil v R)) rest := by
  simp only [RuleAlong] at h
  match kd, h with
  | 0, h => exact ⟨rfl, h.1, h.2⟩
  | 1, h => exact absurd h.1 (by simp [PS.keepK, noRule])
  | kd + 2, h => exact absurd h.1 (by simp [PS.keepK, noRule])

/-- Neither found nor continued. -/
def nowDeadR (badR keep : ℕ → ℕ → ℕ → Bool) (r d : ℕ) : Bool := !badR 0 r d && !keep 0 r d

theorem sndR_nowDead {r d : ℕ} (h : nowDeadR badR keep r d = true) (a : N) : SndR badR keep r d a := by
  unfold nowDeadR at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  intro last used B rest hh hr
  exfalso
  cases rest with
  | nil =>
    simp only [RuleAlong, noRule] at hr
    rcases hr with hr | hr
    · cases hr
    · rw [h.1] at hr; exact absurd hr.1 (by simp)
  | cons x rest =>
    obtain ⟨kd, Q⟩ := x
    cases Q with
    | nil => exact hh.2.2.2.elim
    | cons v R => exact absurd (along_cons hr).2.1 (by rw [h.2]; simp)

/-- What is asked of the state `c` that follows a row of `j + 1` blocks (as `Kid`). -/
def KidR (badR keep : ℕ → ℕ → ℕ → Bool) (mk j r d : ℕ) (c : N) : Prop :=
  bif Nat.beq (mk / 2 ^ j % 2) 1 then SndR badR keep r d c
  else bif nowDeadR badR keep r d then True else SndR badR keep r d dead

theorem kidR_bit {mk j r d : ℕ} {c : N} (h : KidR badR keep mk j r d c)
    {last : List ℕ} {used : List (List ℕ)} {rest : List TRow} (hu : ∀ u ∈ used, PermW 7 u) (hl : PermW 7 last)
    (hp : PCont 7 last used rest) (hr : RuleAlong 7 false noRule badR keep noRule noRule 0 r d last rest) :
    (mk / 2 ^ j) % 2 = 1 ∧ SndR badR keep r d c := by
  unfold KidR at h
  cases hb : Nat.beq (mk / 2 ^ j % 2) 1
  · exfalso
    rw [hb, Bool.cond_false] at h
    have hh : HypR last used 0 rest := ⟨hl, hu, minvN_mono (minvN_zero _ _) (by simp), hp⟩
    have h' : SndR badR keep r d dead := by
      cases hd : nowDeadR badR keep r d
      · rw [hd, Bool.cond_false] at h; exact h
      · exact sndR_nowDead hd dead
    cases h' last used 0 rest hh hr
  · rw [hb, Bool.cond_true] at h
    exact ⟨Nat.eq_of_beq_eq_true hb, h⟩

/-- The six following states are asked for only if `keep` holds. -/
def KidsR (badR keep : ℕ → ℕ → ℕ → Bool) (mk r d : ℕ) (f : ℕ → N) : Prop :=
  keep 0 r d = true → ∀ j, j < 6 → KidR badR keep mk j (r + 1) (d + (5 - j)) (f j)

/-- One label. -/
theorem stepR (F : WFacts) {r d k : ℕ} {T : ℕ → W L6} (hT : TOK leafR T k) {c0 c1 c2 c3 c4 c5 : N}
    (h : (!badR 0 r d || Nat.ble 64 k) = true) (hk : KidsR badR keep (k % 64) r d (pick c0 c1 c2 c3 c4 c5)) :
    SndR badR keep r d (St T c0 c1 c2 c3 c4 c5) := by
  have CE := cenc F
  intro last used B rest hh hr
  obtain ⟨hlast, hused, hB, hcont⟩ := hh
  show @W.rec L6 (fun _ => Bool) (fun g => g c0 c1 c2 c3 c4 c5 B) (T (encB 7 last)) = false
  rw [hT _ (encB_lt F hlast)]
  show @Bool.rec (fun _ => Bool) (succS (pick c0 c1 c2 c3 c4 c5) B false (wrecT (encB 7 last) % 1024) (k % 64) 6
    (wrecT (encB 7 last) / 1024)) false (and' (Nat.ble 64 k) (slotHas 0 6 (wrecT (encB 7 last) / 1024))) = false
  cases hc : and' (Nat.ble 64 k) (slotHas 0 6 (wrecT (encB 7 last) / 1024))
  · show succS _ _ _ _ _ _ _ = false
    cases rest with
    | nil =>
      exfalso
      simp only [RuleAlong, noRule] at hr
      rcases hr with hr | ⟨h1, h2⟩
      · cases hr
      · obtain ⟨i, hi, hD⟩ := CE.s3 last _ hlast (PS.permW_range' 7) h2
        rw [F.st] at hD
        rw [slotHas_of 0 6 _ i hi hD] at hc
        rw [h1, Bool.not_true, Bool.false_or] at h
        rw [h] at hc
        cases hc
    | cons x rest =>
      obtain ⟨kd, Q⟩ := x
      cases Q with
      | nil => exact hcont.elim
      | cons v R =>
        obtain ⟨hR, hperm, hlink, hdoor, hnew, hpw, hcont'⟩ := hcont
        obtain ⟨rfl, hkeep, hr'⟩ := along_cons hr
        have hv : PermW 7 v := hperm v List.mem_cons_self
        have hused' : ∀ u ∈ used ++ v :: R, PermW 7 u := by
          intro u hu
          rcases List.mem_append.mp hu with h | h
          · exact hused u h
          · exact hperm u h
        have hl' := hperm _ (List.getLast_mem (List.cons_ne_nil v R))
        obtain ⟨hbit, hsnd⟩ := kidR_bit (hk hkeep R.length (by omega)) hused' hl' hcont' hr'
        obtain ⟨i, hi, hD⟩ := CE.s3 last v hlast hv (hlink.1 rfl)
        have hO := slotsOK_get (CE.slots3 last hlast) hi
        rw [hD] at hO
        refine succS_complete _ B false _ (k % 64) 6 _ i hi ?_
        refine rowS_complete CE _ hB hused R 5 0 _ v _ 0 [] (by omega) hbit (by simpa using hperm) hdoor hO
          (minvN_zero _ _) (by simpa using hnew) ?_
        intro B' hB'
        rw [Nat.zero_add]
        exact hsnd _ (used ++ v :: R) B' rest ⟨hl', hused', by simpa using hB', hcont'⟩ hr'
  · rfl

/-- The six conditions one by one (for the generated lemmas). -/
theorem kidsR6 {mk r d : ℕ} {c0 c1 c2 c3 c4 c5 : N}
    (h0 : KidR badR keep mk 0 (r + 1) (d + 5) c0) (h1 : KidR badR keep mk 1 (r + 1) (d + 4) c1)
    (h2 : KidR badR keep mk 2 (r + 1) (d + 3) c2) (h3 : KidR badR keep mk 3 (r + 1) (d + 2) c3)
    (h4 : KidR badR keep mk 4 (r + 1) (d + 1) c4) (h5 : KidR badR keep mk 5 (r + 1) d c5) :
    KidsR badR keep mk r d (pick c0 c1 c2 c3 c4 c5) := fun _ j hj =>
  kids6 (P := fun j c => KidR badR keep mk j (r + 1) (d + (5 - j)) c) h0 h1 h2 h3 h4 h5 j hj

/-- A label that is not found and behind which only dead rows can follow. -/
theorem deadR (F : WFacts) {r d : ℕ} (h : badR 0 r d = false)
    (hk : KidsR badR keep 0 r d (pick dead dead dead dead dead dead)) : SndR badR keep r d dead := by
  have hT : TOK leafR (fun q => W.mk (leafR 0 q)) 0 := fun q _ => rfl
  have h' := stepR F hT (by rw [h]; rfl) hk
  intro last used B rest hh hr
  exfalso
  have z : ∀ n x f cq, succS f B false cq 0 n x = true := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro x f cq
      have hj : jsC false cq (x % 1024) 0 = 0 := rfl
      rw [succS_succ, hj]
      exact ih _ _ _
  have e : succS (pick dead dead dead dead dead dead) B false (wrecT (encB 7 last) % 1024) 0 6
    (wrecT (encB 7 last) / 1024) = false := h' last used B rest hh hr
  rw [z] at e
  cases e

/-! ### Cutting -/

/-- A state answers `true` at a word that does not close if every call that it makes does (as `nodeS`). -/
theorem nodeR (f : N) (T : ℕ → W L6) (k : ℕ) (hT : TOK leafR T k) (c0 c1 c2 c3 c4 c5 : N)
    (hf : f = fun q B => @W.rec L6 (fun x => Bool) (fun g => g c0 c1 c2 c3 c4 c5 B) (T q)) (q B : ℕ)
    (L : List (ℕ × ℕ × ℕ)) (hq : Nat.blt q 5040 = true)
    (hc : and' (Nat.ble 64 k) (slotHas 0 6 (wrecT q / 1024)) = false)
    (hL : succK B false (wrecT q % 1024) (k % 64) 6 (wrecT q / 1024) = L) (h : AllK (pick c0 c1 c2 c3 c4 c5) L) :
    f q B = true := by
  subst hf
  show @W.rec L6 (fun _ => Bool) (fun g => g c0 c1 c2 c3 c4 c5 B) (T q) = true
  rw [hT q (by simpa [Nat.blt_eq] using hq)]
  show @Bool.rec (fun _ => Bool) (succS (pick c0 c1 c2 c3 c4 c5) B false (wrecT q % 1024) (k % 64) 6
    (wrecT q / 1024)) false (and' (Nat.ble 64 k) (slotHas 0 6 (wrecT q / 1024))) = true
  rw [hc]
  exact succS_of_calls _ B false _ (k % 64) 6 _ (by rw [hL]; exact allK_spec h)

/-! ### The whole search -/

/-- **If the six states behind the first row are sound and the search from the start word answers `true`, the rule holds
along no sequence.** -/
theorem pstmt_of_auto (F : WFacts) {f : ℕ → N} (hf : ∀ j, j < 6 → SndR badR keep 1 (5 - j) (f j))
    (hs : rowS f 0 6 0 63 wsT 0 = true) : PStmt 7 false noRule badR keep noRule noRule := by
  have CE := cenc F
  refine PS.pstmt_of_no_along ?_
  intro R1 rest hR1 hperm hdoor hpw hcont hrule
  have hbit : (63 / 2 ^ R1.length) % 2 = 1 := by
    interval_cases h : R1.length <;> norm_num
  have h := rowS_complete CE f (B := 0) (used := []) (minvN_zero _ _) (by simp) R1 5 0 63 (List.range' 1 7) wsT 0 []
    hR1 hbit (by simpa using hperm) hdoor CE.ws (minvN_zero _ _) (by simp) (by
      intro B' hB'
      rw [Nat.zero_add]
      exact hf R1.length (by omega) _ (List.range' 1 7 :: R1) B' rest
        ⟨hperm _ (List.getLast_mem _), hperm, by simpa using hB', hcont⟩ hrule)
  rw [h] at hs
  cases hs

/-- **The ring cap from the constants**, for the rule tables `badR`, `keep` of the bound `G`. -/
theorem ringCapT_of_auto (F : WFacts) {M PR : List ℕ} {G : ℕ} (hb : badR = PS.ringBad PR G)
    (hk : keep = PS.ringKeep M PR G) (hM : SeqCapLt 7 0 (fun x => M.getD x 0) (G + 1)) {f : ℕ → N}
    (hf : ∀ j, j < 6 → SndR badR keep 1 (5 - j) (f j)) (hs : rowS f 0 6 0 63 wsT 0 = true) :
    RingCapT 7 (fun x => PR.getD x 0) G := by
  have hst := pstmt_of_auto F hf hs
  rw [hb, hk] at hst
  exact PS.ringCap_of_stmt hM hst

end Rule

end Auto
end SuperpermLowerBounds
