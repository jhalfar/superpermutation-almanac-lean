import FlashZero
import PivotBraidK

/- Gate-by-gate use of a filtered or the original arithmetic diagram.
   The first-row normalization follows Fast7.TurnSound and K16Sound
   by Jakub Halfar (Apache 2.0). -/
namespace SuperpermLowerBounds.Seven.Ports.Flash
open Diagram
open Braid (Calm Earlier calm_of_silent)
open Train (Secure lift addr protected_levels Wide)
open PS (TRow Enc IsSeq relabSeq marks0)
open S (PermW WLink DoorEq Sub)
open KS (walkG fK RuleK KAlong)
open K16 (jsM jsM_bit NoJS NoJSAlong)

variable {enc : List ℕ → ℕ} {fuel fg nt tp : ℕ} {js : Bool} {U : Model}

def Closed (enc : List ℕ → ℕ) (U : Model) (js : Bool) (fuel fg nt tp : ℕ) : Prop :=
  ∃ D : Machine, valid D U 6 = true ∧
    (Calm enc (Train.compile D.code) js fuel fg nt tp ∨ Silent enc D.code js fuel fg nt tp)

theorem statement {C : Scale} {caps : List (List ℕ)} {s lo hi : ℕ}
    (prior : 0 < s → Earlier (PS.capF caps) s lo hi)
    (hk : 3 ≤ 7) (hnt : 0 < nt)
    (hs : ∀ tp, tp < nt → Closed enc (spec C caps s lo hi) js fuel fg nt tp) :
    let U := spec C caps s lo hi
    Secure js U.raw U.light U.heavy U.cut := by
  intro U x0 rest0 hL hjs rigid tags hafter hs0 hrule
  obtain ⟨kd0,Q0⟩ := x0
  have hQ0 : Q0 ≠ [] := hL.pieces_ne (kd0,Q0) List.mem_cons_self
  obtain ⟨v0,R0,rfl⟩ := List.exists_cons_of_ne_nil hQ0
  have hv0 : PermW 7 v0 := hL.words _ List.mem_cons_self v0 List.mem_cons_self
  have hL' := hL.relabel hv0
  have hrule' := KS.ruleK_relab v0 rest0 _ _ _ _ _ hrule
  have hjsA : js = true → NoJSAlong 7 ((v0::R0).getLast (List.cons_ne_nil _ _)) rest0 :=
    fun h => K16.noJSAlong_of_noJS rest0 (kd0,v0::R0) (List.cons_ne_nil _ _)
      (fun y hy => hL.pieces_ne y (List.mem_cons_of_mem _ hy)) (hjs h)
  have hg : v0.map (S.relab v0) = List.range' 1 7 := by
    rw [S.map_relab_self hv0.1,hv0.2.1]
  have hjsR : js = true → NoJSAlong 7
      ((List.range' 1 7 :: R0.map (List.map (S.relab v0))).getLast (List.cons_ne_nil _ _))
      (relabSeq v0 rest0) := by
    intro h
    rw [← hg,K16.getLast_map_cons]
    exact K16.noJSAlong_relab (by omega) hv0 rest0 _
      (hL.words _ List.mem_cons_self _ (List.getLast_mem _))
      (fun y hy => hL.words y (List.mem_cons_of_mem _ hy)) (hjsA h)
  have hshape : relabSeq v0 ((kd0,v0::R0)::rest0) =
      (kd0,List.range' 1 7 :: R0.map (List.map (S.relab v0))) :: relabSeq v0 rest0 := by
    simp [relabSeq,S.map_relab_self hv0.1,hv0.2.1]
  have rg := relabel_rigid rigid v0
  have tg := relabel_tags tags v0
  rw [hshape] at hL' rg tg
  have elen : 7-1-(kd0,v0::R0).2.length =
      7-2-(R0.map (List.map (S.relab v0))).length := by
    simp only [List.length_cons,List.length_map]
    omega
  have after : After (7-1-(kd0,v0::R0).2.length) (relabSeq v0 rest0) :=
    after_relab v0 hafter
  rw [elen] at hrule' after
  generalize R0.map (List.map (S.relab v0)) = R1 at hL' hrule' hjsR after rg tg
  have secure := Train.relabel hs0 v0
  generalize relabSeq v0 rest0 = rest1 at hL' hrule' hjsR after rg tg secure
  have clear := clear_tail (U:=[]) (x:=(kd0,List.range' 1 7 :: R1)) (V:=rest1) hL' tg rg (List.cons_ne_nil _ _)
  simp only [List.length_cons,show 6-(R1.length+1)=7-2-R1.length by omega] at clear
  have hperm : ∀ w ∈ List.range' 1 7 :: R1, PermW 7 w :=
    hL'.words (kd0,List.range' 1 7 :: R1) List.mem_cons_self
  have hcl : List.Pairwise (fun a b => ¬ a ~r b)
      ((List.range' 1 7 :: R1) ++ (rest1.map Prod.snd).flatten) := by
    have := hL'.classes
    simp only [List.map_cons,List.flatten_cons] at this
    exact this
  have hcl' := List.pairwise_append.mp hcl
  have hsz := hL'.size_le (kd0,List.range' 1 7 :: R1) List.mem_cons_self
  have hR1 : R1.length ≤ 7-2 := by
    simp only [List.length_cons] at hsz
    omega
  have hdoor := S.door_chain hk _ hperm
    (hL'.doors (kd0,List.range' 1 7 :: R1) List.mem_cons_self) hcl'.1
  have hcont := PS.pcont_of_seq hk rest1 (kd0,List.range' 1 7 :: R1) (List.range' 1 7 :: R1)
    (List.cons_ne_nil _ _) hL' hcl'.2.2
  have hne1 : ∀ y ∈ rest1, y.2 ≠ [] :=
    fun y hy => hL'.pieces_ne y (List.mem_cons_of_mem _ hy)
  obtain ⟨tp,htp,hP⟩ := KS.kalong_gate (enc:=enc) (fg:=fg) hnt fuel rest1 _ _ _ _ _ _
    (KS.kalong_of_rule (enc:=enc) fg rest1 fuel _ _ _ _ _
      ((List.range' 1 7 :: R1).getLast (List.cons_ne_nil _ _)) hne1 hrule')
  obtain ⟨D,hv,hno⟩ := hs tp htp
  have hin := start hv (h:=7-2-R1.length) (by omega)
  have tr := planned hv hcont hP hrule' after (by decide) (by decide) hin
  rcases hno with hno|hno
  · have tr' := lift tr secure (by decide)
    simp only [addr,Nat.zero_mul,add_zero] at tr'
    have c0 : 6-(List.range' 1 7 :: R1).length = 7-2-R1.length := by
      simp only [List.length_cons]; omega
    have charge := paid_tail (x:=(kd0,List.range' 1 7 :: R1)) prior hL' tg
      (List.cons_ne_nil _ _) (fN:=U.light) (fS:=U.heavy) (cut:=U.cut)
      (by rw [show 6-(kd0,List.range' 1 7 :: R1).2.length = 7-2-R1.length from c0]; exact hrule')
    simp only [c0] at charge
    exact hno R1 rest1 hR1 hperm hdoor hcl'.1 hcont hjsR clear charge tr'
  exact hno R1 rest1 hR1 hperm hdoor hcl'.1 hcont hjsR clear tr

end SuperpermLowerBounds.Seven.Ports.Flash
