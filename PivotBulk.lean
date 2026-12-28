import BulkReady
import PivotFlashK

/- All intervals share the level, profile, fuel and gate rule.
   Blocks can be proved in independent modules. -/
namespace SuperpermLowerBounds.Seven.Ports.Bulk
open Diagram
open Braid (Earlier)
open Train (protected_levels Wide)
open Flash (Closed statement)

variable {C : Scale} {caps : List (List ℕ)} {s lo hi fuel ds nt q cap a b c : ℕ}

def Piece (C : Scale) (caps : List (List ℕ)) (s lo hi fuel ds nt a b : ℕ) : Prop :=
  ∀ tp, a ≤ tp → tp < b →
    Closed (PS.encB 7) (spec C caps s lo hi) true fuel (fuel-ds) nt tp

theorem append (left : Piece C caps s lo hi fuel ds nt a b)
    (right : Piece C caps s lo hi fuel ds nt b c) :
    Piece C caps s lo hi fuel ds nt a c := by
  intro tp l r
  by_cases lt : tp < b
  · exact left tp l lt
  exact right tp (by omega) r

theorem peak_part (h : peak C caps s lo hi true q cap fuel ds nt a b = false) :
    Piece C caps s lo hi fuel ds nt a b := by
  intro tp l r
  simp only [peak,plan_eq] at h
  split at h
  · rename_i hv
    exact ⟨_,hv,.inl (Bulk.launch_silent rfl h l r)⟩
  contradiction

theorem cap_mixed (C : Scale) (caps : List (List ℕ)) (s lo hi fuel ds nt : ℕ)
    (slope : Slope (PS.capF caps) s lo hi)
    (prior : 0 < s → Earlier (PS.capF caps) s lo hi)
    (wide : Wide (PS.capF caps) s lo hi) (hn : 0 < nt)
    (init : 0 ≤ previous C ⟨PS.capF caps,s,lo,hi⟩ 0 0 0)
    (hs : Piece C caps s lo hi fuel ds nt 0 nt)
    (hlow : ∀ j, j < s → PS.SeqCapLt 7 j (PS.capF caps j) (hi+1))
    (hprev : PS.SeqCapLt 7 s (PS.capF caps s) lo) :
    PS.SeqCapLt 7 s (PS.capF caps s) (hi+1) := by
  apply protected_levels (js:=true) slope wide hlow hprev (tables_sound C _ init)
  exact statement prior (by decide) hn (fun tp lt => hs tp (Nat.zero_le _) lt)

end SuperpermLowerBounds.Seven.Ports.Bulk
