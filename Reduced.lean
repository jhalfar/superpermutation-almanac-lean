import Exclude

namespace SuperpermLowerBounds.Seven.Grade
open PS J15 J16 Mixed T5901 T5901J
open Paid (closedRow)
set_option maxHeartbeats 3200000

abbrev spec9 : List (ℕ × ℕ × ℕ) := [(0,9,15),(0,9,82),(6,0,0)]
abbrev spec16 (i : ℕ) : List (ℕ × ℕ × ℕ) := [(0,lo i,i),(0,16,82),(6,0,0)]
def seeds9 (a b : ℕ) : Bool :=
  SeedJ16.jSearch D16tab closedRow spec9 tripleRules 52 82 2 256 [] true a b
def rim16 (i : ℕ) : Bool :=
  RimJ16.jSearch D16tab closedRow (spec16 i) (rules i) 52 82 2 256 [] true 0 1
def tail16 (a b : ℕ) : Bool :=
  (List.range' a (b-a)).any fun t => rim16 (t+16)

theorem sub9 : AnyRear (headQ 9 15) := rearOf (by decide) (by decide) le_rfl

theorem sub16 {i : ℕ} (a : 16 ≤ i) (b : i ≤ 74) : AnyRear (first i) :=
  rearOf (by unfold lo; split <;> omega) (by omega) (le_max_left _ _)

theorem guarded9 (cert : Seeds7.Audit) (eight : Low 8 8) :
    Seeds7.Normal (trimmed (headQ 9 15) 9) 2 10 16 43 9 52 82 2 :=
  trimNormal (by decide) eight sub9 (normalized cert eight)

theorem lift9 (hRX : LimitedRX) (eight : Low 8 8) :
    Rim.Fence (trimmed (headQ 9 15) 9) 52 82 2 :=
  shrinkFence (by decide) eight sub9 (fence9 hRX eight)

theorem same16 (i : ℕ) : staged (spec16 i) (rules i) = trimmed (first i) 16 := by
  change [((0,lo i,i),max (need i) (-1000),1000),headQ 16 82,line] = _
  have a : -1000 ≤ need i := by unfold need; omega
  rw [max_eq_left a]

theorem safe16 (i : ℕ) (u : i ≤ 74) :
    Safe closedRow (trimmed (first i) 16) (rules i) 52 82 2 256 [] := by
  obtain ⟨_,hnp,hV,hW,hbm,hfuel,hpr,_,hS,_,_,hpa,hab,hXL,
    habh,hrp,hoi,_,_,_,hvlo,hvhi,hgs,hgsLen⟩ := safe i u
  have hz : ¬ (rules i).oi + 1 < (trimmed (first i) 16).length := by
    change ¬ (9:ℕ)+1 < 3
    decide
  refine ⟨List.cons_ne_nil _ _,hnp,hV,hW,hbm,hfuel,hpr,?_,hS,?_,?_,hpa,hab,hXL,habh,hrp,hoi,
    fun x => (hz x).elim,fun x => (hz x).elim,?_,hvlo,hvhi,hgs,hgsLen⟩
  · simp [trimmed,headQ,first,line,lo]
    split <;> omega
  · change ∀ q ∈ trimmed (first i) 16, q.1.1 ≤ 6+1
    simp [trimmed,headQ,first,line]
  · intro j hj
    change j < 3 at hj
    interval_cases j <;> exact ⟨rfl,rfl⟩
  simp [trimmed,headQ,first,line,need]

theorem lift16 {i : ℕ} (a : 16 ≤ i) (b : i ≤ 74) (head : Run 15)
    (f : Rim.Fence (pair i) 52 82 2) :
    Rim.Fence (staged (spec16 i) (rules i)) 52 82 2 := by
  rw [same16]
  exact shrinkFence (by decide) head (sub16 a b) f

end SuperpermLowerBounds.Seven.Grade
