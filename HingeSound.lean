import HingeSweep
import Replay

/- Geometric completeness for a precompiled arithmetic path.
   The row traversal follows Fast7.TurnSound.drive_complete,
   including the word argument of Jakub Halfar (Apache 2.0). -/
namespace SuperpermLowerBounds.Seven.Ports.Hinge
open Diagram
open PS (TRow Enc MInv LinkK PCont IsSeq relabSeq marks0)
open S (PermW WLink DoorEq Sub)
open KS (walkG fK RuleK KAlong)
open K16 (jsM jsM_bit NoJS NoJSAlong)
variable {enc : List ℕ → ℕ} {ci nxt : ℕ → ℕ} {s3 s4 : ℕ → List ℕ} {jl : List ℕ}
    {st : ℕ} {js u : Bool} {fg nt tp : ℕ} {code : Array Line}

theorem loop_complete (E : Enc 7 enc ci nxt s3 s4 jl st) :
    ∀ (fuel : ℕ) (rest : List TRow) (B : ByteArray) (last : List ℕ)
      (used : List (List ℕ)) (i prev top occ : ℕ),
      PermW 7 last → (∀ u ∈ used, PermW 7 u) → Visible enc ci B top occ used → PCont 7 last used rest →
      Planned enc code fg nt tp fuel i prev last rest →
      (js = true → NoJSAlong 7 last rest) → Clear prev last rest →
      Own enc ci nxt prev last used →
      (main ci nxt s3 s4 code js fg nt tp fuel i (enc last) prev top occ B).size = 0 := by
  intro fuel
  induction fuel
  · intros
    unfold main
    rw [loop]
    exact ByteArray.size_empty
  rename_i fuel ih
  intro rest B last used i prev top occ hlast hused hM hcont tr hjs clear own
  rw [run_main]
  by_cases hb : code[i]!.bad = true
  · rw [ite_eq_left hb]
    exact ByteArray.size_empty
  rw [ite_eq_right hb]
  cases tr
  · exact (hb (by assumption)).elim
  rename_i kd v R rest' hkd length inside allowed later hgate
  have gate : (fuel != fg || (enc last + 8192*code[i]!.d) % nt == tp) = true := by
    simpa [or_iff_not_imp_left] using hgate
  rw [ite_eq_left gate]
  obtain ⟨hR,hperm,hlink,hdoor,hnew,hpw,hcont'⟩ := hcont
  have hjs1 : js = true → R ≠ [] → ¬ v ~r K16.tau2 7 last := fun h => (hjs h).1
  have hjs2 : js = true → NoJSAlong 7 ((v::R).getLast (List.cons_ne_nil v R)) rest' :=
    fun h => (hjs h).2
  have hpv : PermW 7 v := hperm v List.mem_cons_self
  have hused' : ∀ u ∈ used ++ v::R, PermW 7 u := by
    intro u hu
    rcases List.mem_append.mp hu with h|h
    · exact hused u h
    · exact hperm u h
  simp only [Clear] at clear
  have clean : Clear (7-2-R.length) ((v::R).getLast (List.cons_ne_nil _ _)) rest' := by
    simpa only [List.length_cons,show 6-(R.length+1)=7-2-R.length by omega] using clear.2
  let a := action code[i]! prev kd
  have hgo : (a.mask != 0) = true := by
    apply bne_iff_ne.mpr
    intro h
    have b : (a.mask / 2^R.length) % 2 = 1 := allowed
    simp [h] at b
  have own' := row_owns (used:=used ++ v::R) E hperm hdoor hpw hR
    (fun _ hw => List.mem_append_right _ hw)
  obtain ⟨g,mem,x,hx,eq,bit⟩ :=
    included (m:=a.mask) E hlast hpv hused own (fun _ hu => hnew _ hu _ List.mem_cons_self)
      hlink hkd hR clear.1 hjs1 allowed
  have done : ∀ Z, Visible enc ci Z top occ used →
      (batch ci nxt s3 s4 code js fg nt tp fuel (enc last) prev kd top occ a Z).size = 0 := by
    intro Z viz
    unfold batch
    rw [ite_eq_left hgo]
    apply sweep_found (more:=v::R) orderly compatible mem hx _ viz
    rw [eq]
    apply grant E orderly hR bit hperm hdoor hused hnew hpw
    intro t z X hX
    exact ih rest' X _ (used ++ v::R) a.dest[5-R.length]! (5-R.length) t z (hperm _ (List.getLast_mem _))
      hused' hX hcont' later hjs2 clean own'
  dsimp only
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hkd with hk0|hk1
  · have hf := done B hM
    simp only [a,hk0,action,ite_true] at hf
    rw [ite_eq_left hf]
    exact hf
  split
  · assumption
  have hq := done _ (hM.sub (batch_returns (ci:=ci) (nxt:=nxt) (s3:=s3) (s4:=s4)
    (code:=code) (js:=js) (fg:=fg) (nt:=nt) (tp:=tp) (f:=fuel) (q:=enc last) (prev:=prev)
    (e:=0) (top:=top) (occ:=occ) (a:=screen prev code[i]!.left)))
  simpa only [a,hk1,action,one_ne_zero,ite_false] using hq

end SuperpermLowerBounds.Seven.Ports.Hinge
