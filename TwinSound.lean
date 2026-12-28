import TwinStep

/- Geometric completeness for a precompiled arithmetic path.
   The row traversal follows Fast7.TurnSound.drive_complete,
   including the word argument of Jakub Halfar (Apache 2.0). -/
namespace SuperpermLowerBounds.Seven.Ports.Twin
open Diagram
open Flash (light_admit Recent recent)
open Hinge (Visible)
open Braid (Charge paid_admit admit_sweep paid_sweep)
open PS (TRow Enc MInv LinkK PCont IsSeq relabSeq marks0)
open S (PermW WLink DoorEq Sub)
open KS (walkG fK RuleK KAlong)
open K16 (jsM jsM_bit NoJS NoJSAlong)
variable {enc : List ℕ → ℕ} {ci nxt key : ℕ → ℕ} {s3 s4 : ℕ → List ℕ} {jl : List ℕ}
    {st : ℕ} {js u : Bool} {fg nt tp : ℕ} {code : Array Line}

theorem loop_complete (E : Enc 7 enc ci nxt s3 s4 jl st) (keys : Toll.Codes enc key) (active : js = true) {g : Gate} (ok : tp = g.target) :
    ∀ (fuel : ℕ) (rest : List TRow) (B : ByteArray) (last : List ℕ)
      (used : List (List ℕ)) (i prev top occ : ℕ),
      PermW 7 last → (∀ u ∈ used, PermW 7 u) → Visible enc ci B top occ used → PCont 7 last used rest →
      Planned enc code fg nt tp fuel i prev last rest →
      Planned enc code g.later g.parts g.part fuel i prev last rest →
      (js = true → NoJSAlong 7 last rest) → Clear prev last rest →
      Recent enc ci nxt prev last used → Charge prev last rest →
      (primary ci nxt key s3 s4 code js fg nt g fuel i (enc last) prev top occ B).size = 0 := by
  intro fuel
  induction fuel
  · intros
    unfold primary
    rw [loop]
    exact ByteArray.size_empty
  rename_i fuel ih
  intro rest B last used i prev top occ hlast hused hM hcont tr nextPlan hjs clear own tax
  rw [run_primary]
  by_cases hb : code[i]!.bad = true
  · rw [ite_eq_left hb]
    exact ByteArray.size_empty
  rw [ite_eq_right hb]
  cases tr
  · exact (hb (by assumption)).elim
  rename_i kd v R rest' hkd length inside allowed later hgate
  by_cases atGate : fuel = fg
  · have keyOk : (enc last + 8192*code[i]!.d) % nt = g.target := by
      simpa [atGate,ok] using hgate
    rw [ite_eq_right (by simp [atGate]), ite_eq_left (by simp [keyOk])]
    exact Bulk.loop_complete E keys active (g:=⟨g.part,g.part+1⟩)
      (tp:=g.part) (by simp [Bulk.Span.test]) (fuel+1) _ _ _ _ _ _ _ _
      hlast hused hM hcont nextPlan hjs clear own tax
  rw [ite_eq_left (bne_iff_ne.mpr atGate)]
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
  have subsequent : Planned enc code g.later g.parts g.part fuel
      a.dest[5-R.length]! (5-R.length) ((v::R).getLast (List.cons_ne_nil _ _)) rest' := by
    cases nextPlan
    · exact (hb (by assumption)).elim
    assumption
  have hgo : (a.mask != 0) = true := by
    apply bne_iff_ne.mpr
    intro h
    have b : (a.mask / 2^R.length) % 2 = 1 := allowed
    simp [h] at b
  have own' := recent (used:=used ++ v::R) E hperm hdoor hpw hR
    (fun _ hw => List.mem_append_right _ hw)
  simp only [Charge,Toll.Safe,Toll.Divide.Safe,Toll.DropFour.Safe] at tax
  have tax' : Charge (5-R.length) ((v::R).getLast (List.cons_ne_nil _ _)) rest' := by
    have e : 6-(v::R).length = 5-R.length := by simp only [List.length_cons]; omega
    rw [← e]
    exact ⟨tax.1.2.2,tax.2.1.2.2,tax.2.2.2.2⟩
  have fin : ∀ t z Z, Visible enc ci Z t z (used ++ v::R) →
      (go ci nxt key s3 s4 code js fg nt g fuel a (5-R.length)
        (enc ((v::R).getLast (List.cons_ne_nil _ _))) t z Z).size = 0 := by
    intro t z X hX
    exact ih rest' X _ (used ++ v::R) a.dest[5-R.length]! (5-R.length) t z (hperm _ (List.getLast_mem _))
      hused' hX hcont' later subsequent hjs2 clean own' tax'
  have done : ∀ Z, Visible enc ci Z top occ used →
      (batch ci nxt key s3 s4 code js fg nt g fuel (enc last) prev kd top occ a Z).size = 0 := by
    intro Z viz
    unfold batch
    rw [ite_eq_left hgo]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hkd with hk0|hk1
    · subst kd
      subst js
      rw [ite_eq_left (show 0 = (0 : ℕ) from rfl)]
      have mem := light_admit (m:=a.mask) (key:=key) E hlast hpv hused own
        hnew hperm hdoor hlink hR clear.1 hjs1 allowed
      exact admit_sweep E orderly compatible mem hR hperm hdoor hused hnew hpw fin viz
    subst kd
    rw [ite_eq_right one_ne_zero]
    have mem := paid_admit (m:=a.mask) (prev:=prev) (js:=js) E keys hlast hpv (hlink.2 rfl)
      hR allowed (fun h => h.elim (tax.1.1 rfl) (tax.2.2.1 rfl)) (tax.2.1.1 rfl)
      (fun h => h.elim (tax.1.2.1 rfl) (tax.2.2.2.1 rfl)) (tax.2.1.2.1 rfl)
    exact paid_sweep E orderly compatible mem hR hperm hdoor hused hnew hpw fin viz
  dsimp only
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hkd with hk0|hk1
  · have hf := done B hM
    simp only [a,hk0,action,ite_true] at hf
    rw [ite_eq_left hf]
    exact hf
  split
  · assumption
  have hq := done _ (hM.sub (batch_returns (ci:=ci) (nxt:=nxt) (key:=key) (s3:=s3) (s4:=s4)
    (code:=code) (js:=js) (fg:=fg) (nt:=nt) (g:=g) (f:=fuel) (q:=enc last) (prev:=prev)
    (e:=0) (top:=top) (occ:=occ) (a:=screen prev code[i]!.left)))
  simpa only [a,hk1,action,one_ne_zero,ite_false] using hq

end SuperpermLowerBounds.Seven.Ports.Twin
