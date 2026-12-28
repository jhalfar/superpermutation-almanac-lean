import PivotBulk

namespace SuperpermLowerBounds.Seven.Ports.Bulk
open Diagram T5901
open PS (SeqCapLt capF)

open Braid (Full rates)

theorem ordered0 {C : Scale} {ds nt : ℕ} (hn : 0 < nt)
    (init : 0 ≤ previous C ⟨capF D16tab,0,66,96⟩ 0 0 0)
    (h : Piece C D16tab 0 66 96 150 ds nt 0 nt) : K16.K0 := by
  have cmp := Train.limits_sound (P:=capF D16tab) (s:=0) (lo:=66) (hi:=96) (by decide +kernel)
  exact cap_mixed C D16tab 0 66 96 150 ds nt cmp.1
    (fun p => absurd p (by decide)) cmp.2 hn init h

theorem standard {s bot hi : ℕ} {C : Scale} {ds nt : ℕ} (hn : 0 < nt)
    (ck : Train.limits (capF D16tab) s (bot+1) hi = true)
    (cp : rates (capF D16tab) s (bot+1) hi = true)
    (init : 0 ≤ previous C ⟨capF D16tab,s,bot+1,hi⟩ 0 0 0)
    (prior : SeqCapLt 7 (s-1) (capF D16tab (s-1)) (hi+7))
    (h : Piece C D16tab s (bot+1) hi 150 ds nt 0 nt) : K16.FRow D16tab s bot hi := by
  apply cap_mixed C D16tab s (bot+1) hi 150 ds nt (Train.limits_sound ck).1 _
    (Train.limits_sound ck).2 hn init h
  intro _
  refine ⟨prior,?_⟩
  intro d hd hu
  cases d
  · omega
  rename_i i
  exact of_decide_eq_true (checkAll_get (i:=i) cp (by omega)) hd

theorem ordered1 {C : Scale} {ds nt : ℕ} (hn : 0 < nt)
    (init : 0 ≤ previous C ⟨capF D16tab,1,56,90⟩ 0 0 0)
    (prior : Full 0)
    (h : Piece C D16tab 1 56 90 150 ds nt 0 nt) : K16.K1 :=
  standard (bot:=55) hn (by decide +kernel) (by decide +kernel) init prior h

theorem ordered2 {C : Scale} {ds nt : ℕ} (hn : 0 < nt)
    (init : 0 ≤ previous C ⟨capF D16tab,2,52,84⟩ 0 0 0)
    (prior : Full 1)
    (h : Piece C D16tab 2 52 84 150 ds nt 0 nt) : K16.K2 :=
  standard (bot:=51) hn (by decide +kernel) (by decide +kernel) init prior h

theorem ordered3 {C : Scale} {ds nt : ℕ} (hn : 0 < nt)
    (init : 0 ≤ previous C ⟨capF D16tab,3,49,78⟩ 0 0 0)
    (prior : Full 2)
    (h : Piece C D16tab 3 49 78 150 ds nt 0 nt) : K16.K3 :=
  standard (bot:=48) hn (by decide +kernel) (by decide +kernel) init prior h

theorem ordered4 {C : Scale} {ds nt : ℕ} (hn : 0 < nt)
    (init : 0 ≤ previous C ⟨capF D16tab,4,42,72⟩ 0 0 0)
    (prior : Full 3)
    (h : Piece C D16tab 4 42 72 150 ds nt 0 nt) : K16.K4 :=
  standard (bot:=41) hn (by decide +kernel) (by decide +kernel) init prior h

-- Finish with Flash.ladder on the same first four seeds.
end SuperpermLowerBounds.Seven.Ports.Bulk
