import TwinSound

/- An open interface for certificate replay. It suffices to exclude a
   normalized first row and a precompiled arithmetic path. -/
namespace SuperpermLowerBounds.Seven.Ports.Twin
open Diagram
open Flash (assemble recent)
open Hinge (Visible)
open Braid (Calm starts actions mode)
open PS (TRow Enc MInv LinkK PCont IsSeq relabSeq marks0)
open S (PermW WLink DoorEq Sub)
open KS (walkG fK RuleK KAlong)
open K16 (jsM jsM_bit NoJS NoJSAlong)

variable {enc : List ℕ → ℕ} {ci nxt key : ℕ → ℕ} {s3 s4 : ℕ → List ℕ} {jl : List ℕ}
    {st sz fuel : ℕ} {js u : Bool} {fg nt tp : ℕ} {code : Array Line}

theorem unit_silent (E : Enc 7 enc ci nxt s3 s4 jl st) (keys : Toll.Codes enc key) (active : js = true)
    {later parts : ℕ} (hm : 0 < parts)
    (closed : ∀ j, j < parts → unit ci nxt (fun q => Flash.choose (assemble ci nxt s3 (starts key nxt s4 0) q))
      (fun q p => actions ci nxt key s3 s4 q (mode p))
      st code js sz fuel fg nt ⟨tp,later,parts,j⟩ = false) :
    Calm enc code js fuel fg nt tp := by
  intro R1 rest1
  dsimp only
  intro hR1 hperm hdoor hcl hcont hjsR clear tax tr
  obtain ⟨j,hj,extra⟩ := second_gate (later:=later) hm tr
  let g : Gate := ⟨tp,later,parts,j⟩
  have hno := closed j hj
  have own := recent E hperm hdoor hcl hR1 (used:=List.range' 1 7 :: R1) (fun _ hw => hw)
  have h := PS.walk_complete E
    (fun n e B => primary ci nxt key s3 s4 code js fg nt g fuel n e n 2 0 B)
    (fun _ _ _ => (loop_returns _ _ _ _ _ _ _ _ _ _ _ _ _ _).sub) R1 (7-2)
    (List.range' 1 7) (marks0 sz) [] (show R1.length ≤ 7-2 by omega) hperm hdoor (PS.minv_marks0 enc ci sz) (by simp)
    (by simp) hcl (by
      intro B' hB'
      exact loop_complete E keys active (g:=g) (tp:=tp) rfl fuel rest1 B' _
        (List.range' 1 7 :: R1) _ (5-R1.length) 2 0 (hperm _ (List.getLast_mem _)) hperm
        (Visible.initial (by simpa using hB')) hcont tr extra hjsR clear own tax)
  rw [show 7-2+1 = 7-1 by omega,← E.st_eq] at h
  unfold unit at hno
  unfold primary g at h
  simp [h] at hno

theorem launch_silent {ds level parts : ℕ}
    (hm : 0 < parts) (h : launch code fuel ds nt tp level parts 0 parts = false) :
    Calm (PS.encB 7) code true fuel (fuel-ds) nt tp := by
  unfold launch at h
  simp only [Flash.lookup_eq,Braid.selectPlans_eq] at h
  apply unit_silent (PS.encB_enc 7 (by decide) (by decide)) Toll.realCodes rfl
    (later:=fuel-level) (sz:=(PS.permCodes 7 7).length) hm
  intro j hj
  exact KS.par_false h j (Nat.zero_le _) hj

theorem peak_part {C : Scale} {caps : List (List ℕ)} {s lo hi q cap ds level parts : ℕ}
    (hm : 0 < parts)
    (h : peak C caps s lo hi q cap fuel ds nt tp level parts 0 parts = false) :
    Bulk.Piece C caps s lo hi fuel ds nt tp (tp+1) := by
  intro x l r
  have : x = tp := by omega
  subst x
  simp only [peak,plan_eq] at h
  split at h
  · exact ⟨_, by assumption, .inl (launch_silent hm h)⟩
  contradiction

end SuperpermLowerBounds.Seven.Ports.Twin
