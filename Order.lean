import Seven.Rings
import LowerBounds.SeedJ16Sound

/- A small first-ring search for Paid.Third.
   Weight w and value g give grade 5g−3w. The combined grade must be
   at least 14. The sequence contributes at most 43. -/
namespace SuperpermLowerBounds.Seven.Grade
open T5901J T5901 PS J16 J15 Mixed
set_option maxHeartbeats 2400000

def grade (L : List TRow) : ℤ := 5 * KS.valT L - 3 * (KS.wtT L : ℤ)

theorem slope (hK : K16.TheoremK16) {L : List TRow}
    (hs : KS.IsPiece (.seq 5) L) (hw : KS.wtT L ≤ 66) : grade L ≤ 43 := by
  obtain ⟨hl,_,ht,h5⟩ := hs
  have hh : holesT 7 L + 6*linksT L ≤ 66 := hw
  have table : ∀ s ≤ 5, ∀ h ≤ 66-6*s, 5*capF D16tab s h ≤ 8*h + 43*s + 43 := by
    decide +kernel
  have hc := hK (linksT L) (by omega) L hl ht rfl (by omega)
  have he := table (linksT L) h5 (holesT 7 L) (by omega)
  unfold grade KS.valT KS.wtT
  omega

def need (i : ℕ) : ℤ := max 7 (↑((3*i-10)/5 : ℕ))
def lo (i : ℕ) : ℕ := if i = 15 then 8 else i
abbrev first (i : ℕ) : Q := ((0,lo i,i),(need i,1000))
abbrev rear : Q := ((0,8,82),(7,1000))
abbrev line : Q := ((6,0,0),(-1000,1000))
abbrev pair (i : ℕ) := [first i,rear,line]
abbrev Run (i : ℕ) := JV 7 (pair i) 52 82 2
abbrev Check (i : ℕ) := Rim.Fence (pair i) 52 82 2 → Run i

theorem mono (i : ℕ) : need i ≤ need (i+1) := by
  unfold need
  omega

theorem predecessor {i : ℕ} (hi : 15 ≤ i) (h : Run i) :
    JV 7 [Rim.before (first (i+1)),rear,line] 52 82 2 := by
  have e : lo (i+1) - 1 = i := by unfold lo; split <;> omega
  simp only [Rim.before,e]
  intro Ls hp sh hw
  cases hp
  rename_i A As ha t
  refine h (A::As) (.cons ?_ t) sh hw
  obtain ⟨hs,hz,h2,hc,x,y⟩ := ha.1
  refine ⟨⟨hs,hz,h2,hc,?_,y⟩,fun _ => ⟨(mono i).trans (ha.2 rfl).1,(ha.2 rfl).2⟩⟩
  change lo i ≤ holesT 7 A
  change i ≤ holesT 7 A at x
  unfold lo
  split <;> omega

theorem fence (hRX : LimitedRX) {i : ℕ} (hi : 15 ≤ i) (h : Run i) :
    Rim.Fence (pair (i+1)) 52 82 2 := by
  intro a q b he ht
  cases a
  · simp only [pair,List.nil_append,List.cons.injEq] at he
    rw [← he.1, ← he.2]
    refine ⟨?_,predecessor hi h⟩
    change 8 ≤ lo (i+1)
    unfold lo
    split <;> omega
  rename_i x xs
  cases xs
  · simp only [pair,List.nil_append,List.cons_append,List.cons.injEq] at he
    rw [← he.1, ← he.2.1, ← he.2.2]
    refine ⟨le_rfl,?_⟩
    intro Ls hp _ _
    obtain ⟨L,hL⟩ := Paid.member (q:=Rim.before rear) hp (by simp)
    exact (Paid.no_seven (q:=rear) hRX rfl (by decide) hL).elim
  rename_i y ys
  cases ys
  · simp only [pair,List.nil_append,List.cons_append,List.cons.injEq] at he
    rw [← he.2.2.1] at ht
    contradiction
  simp [pair] at he

theorem allRuns (hRX : LimitedRX) (start : Run 15)
    (steps : ∀ i, 16 ≤ i → i ≤ 74 → Check i) :
    ∀ i, 15 ≤ i → i ≤ 74 → Run i := by
  intro i hi
  induction i,hi using Nat.le_induction with
  | base => exact fun _ => start
  | succ i hi ih =>
    intro top
    exact steps (i+1) (by omega) top (fence hRX hi (ih (by omega)))

theorem weight {A : List TRow} (ha : KS.IsPiece .ring A) :
    KS.wtT A = holesT 7 A := by simp [KS.wtT,linksT_zero ha.2.1]

theorem ringBound (hK : K16.TheoremK16) {L : List TRow}
    (hl : KS.IsPiece .ring L) (hw : KS.wtT L ≤ 82) : valK 7 L ≤ 1000 := by
  have h := hK 0 (by decide) L hl.1 (fun t ht => by rw [hl.2.1 t ht]; omega)
    (linksT_zero hl.2.1) (by rw [weight hl] at hw; omega)
  have table : ∀ d ≤ 82, capF D16tab 0 d ≤ 200 := by decide +kernel
  have b := table _ (show holesT 7 L ≤ 82 from (weight hl) ▸ hw)
  rw [ring_val hl.2.1]
  omega

theorem useRun (hK : K16.TheoremK16) (checks : ∀ i, 15 ≤ i → i ≤ 74 → Run i)
    {A B C : List TRow} (ra : K16.IsPieceP Paid.wanted .ring A)
    (sb : K16.IsPieceP Paid.wanted (.seq 5) B) (rc : K16.IsPieceP Paid.wanted .ring C)
    (sh : KS.SharedLe [A,C,B] 2)
    (hw : KS.wtT A + KS.wtT B + KS.wtT C ≤ 82) (s : -14 ≤ grade A) :
    KS.valT A + KS.valT B + KS.valT C < 52 := by
  have wa := weight ra.1
  have wc := weight rc.1
  have a8 : 8 ≤ holesT 7 A := ra.2.1
  have c8 : 8 ≤ holesT 7 C := rc.2.1
  have ag : 7 ≤ KS.valT A := ra.2.2
  let i := max 15 (holesT 7 A)
  have h : Run i := checks i (by unfold i; omega) (by unfold i; omega)
  have fa : IsPieceV 7 (first i) A := by
    refine ⟨ring_piece ra.1 ?_ (le_max_right _ _),fun _ => ⟨?_,ringBound hK ra.1 (by omega)⟩⟩
    · unfold lo i
      split <;> omega
    change need i ≤ valK 7 A
    rw [← valT_eq]
    unfold grade at s
    unfold need i
    omega
  have fc : IsPieceV 7 rear C := by
    refine ⟨ring_piece rc.1 c8 (by omega),
      fun _ => ⟨?_,ringBound hK rc.1 (by omega)⟩⟩
    rw [← valT_eq]
    exact rc.2.2
  have z := h [A,C,B] (.cons fa (.cons fc (.cons
      (rel_seq (P:=Paid.wanted) (s:=5) (W:=82) (-1000,1000) _ sb (by omega)) .nil)))
    (sh_of_sharedLe sh)
    (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,← wtT_eq]; omega)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,← valT_eq] at z
  omega

theorem third (hK : K16.TheoremK16) (hRX : LimitedRX) (start : Run 15)
    (steps : ∀ i, 16 ≤ i → i ≤ 74 → Check i) : Paid.Third := by
  have checks := allRuns hRX start steps
  intro Ls hp sh hw
  cases hp
  rename_i A As ha hAs
  cases hAs
  rename_i B Bs hb hBs
  cases hBs
  rename_i C Cs hc hCs
  cases hCs
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at hw ⊢
  rcases le_or_gt (-14) (grade A) with l|l
  · have := useRun hK checks ha hb hc
      (Paid.orderedShare sh (List.Perm.cons _ (List.Perm.swap _ _ []))) (by omega) l
    omega
  rcases le_or_gt (-14) (grade C) with r|r
  · have := useRun hK checks hc hb ha
      (Paid.orderedShare sh ((List.Perm.cons _ (List.Perm.swap _ _ [])).trans
        (List.reverse_perm [A,B,C]))) (by omega) r
    omega
  have wa := weight ha.1
  have wc := weight hc.1
  have a8 : 8 ≤ holesT 7 A := ha.2.1
  have c8 : 8 ≤ holesT 7 C := hc.2.1
  have bs := slope hK hb (by omega)
  unfold grade at l r bs
  omega

end SuperpermLowerBounds.Seven.Grade
