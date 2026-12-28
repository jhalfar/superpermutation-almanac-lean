import Guarded

namespace SuperpermLowerBounds.Seven.Grade
open PS J15 J16 Mixed T5901 T5901J
open Paid (closedRow)
set_option maxHeartbeats 3200000

abbrev gates : List (ℕ × ℕ × ℕ) := [(1,4,13),(1,9,7)]
abbrev tripleRules : Rules := rules 15
abbrev smallSpec (l u : ℕ) := [(0,l,u),(0,8,82),(6,0,0)]
def seeds (l u : ℕ) (gs : List (ℕ × ℕ × ℕ)) (a b : ℕ) : Bool :=
  SeedJ16.jSearch D16tab closedRow (smallSpec l u) tripleRules 52 82 2 256 gs true a b

theorem none : Prior 8 := by
  intro Ls hp
  cases hp
  rename_i a t ha _
  have x : 8 ≤ holesT 7 a := ha.1.2.2.2.2.1
  have y : holesT 7 a ≤ 7 := ha.1.2.2.2.2.2
  omega

theorem fence9 (hRX : LimitedRX) (last : Low 8 8) :
    Rim.Fence (lowQ 9 15) 52 82 2 := by
  intro a q b he ht
  cases a
  · simp only [lowQ,List.nil_append,List.cons.injEq] at he
    rw [← he.1, ← he.2]
    exact ⟨by decide,last⟩
  rename_i x xs
  cases xs
  · simp only [lowQ,List.nil_append,List.cons_append,List.cons.injEq] at he
    rw [← he.1, ← he.2.1, ← he.2.2]
    refine ⟨le_rfl,?_⟩
    intro Ls hp _ _
    obtain ⟨L,hL⟩ := Paid.member (q:=Rim.before rear) hp (by simp)
    exact (Paid.no_seven (q:=rear) hRX rfl (by decide) hL).elim
  rename_i y ys
  cases ys
  · simp only [lowQ,List.nil_append,List.cons_append,List.cons.injEq] at he
    rw [← he.2.2.1] at ht
    contradiction
  simp [lowQ] at he

theorem joinLow (a : Low 8 8) (b : Low 9 15) : Run 15 := by
  intro Ls hp sh hw
  cases hp
  rename_i x t hx rest
  obtain ⟨i,p,n,q,lo,hi⟩ := hx.1
  rcases le_or_gt (holesT 7 x) 8 with h|h
  · exact a (x::t) (.cons ⟨⟨i,p,n,q,lo,h⟩,hx.2⟩ rest) sh hw
  exact b (x::t) (.cons ⟨⟨i,p,n,q,h,hi⟩,hx.2⟩ rest) sh hw

end SuperpermLowerBounds.Seven.Grade
