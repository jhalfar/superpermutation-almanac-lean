import Order

/- Ring windows numbered 0..59. Window t uses the initial 8..15
   range if t=0 and the single weight t+15 otherwise. -/
namespace SuperpermLowerBounds.Seven.Grade
open T5901J T5901 PS J16 J15 Mixed
open Paid (closedRow)
set_option maxHeartbeats 3200000

def specs (i : ℕ) : List (ℕ × ℕ × ℕ) := [(0,lo i,i),(0,8,82),(6,0,0)]
def rules (i : ℕ) : Rules :=
  ⟨[(need i,1000),(7,1000),(-1000,1000)],true,2,10,16,43,9⟩

def tryRing (i : ℕ) : Bool :=
  RimJ16.jSearch D16tab closedRow (specs i) (rules i) 52 82 2 256 [] true 0 1

def range (a b : ℕ) : Bool :=
  (List.range' a (b-a)).any fun t => tryRing (t+15)

theorem same (i : ℕ) : staged (specs i) (rules i) = pair i := by
  change [((0,lo i,i),max (need i) (-1000),1000),rear,line] = pair i
  have a : -1000 ≤ need i := by unfold need; omega
  rw [max_eq_left a]

theorem safe (i : ℕ) (u : i ≤ 74) : Safe closedRow (pair i) (rules i) 52 82 2 256 [] := by
  have size : (pair i).length = 3 := rfl
  have levelsEq : levels (pair i) = 6 := rfl
  have ordered : ¬ (rules i).oi + 1 < (pair i).length := by
    change ¬ (9:ℕ)+1 < 3
    decide
  have hpos : 7 ≤ need i := le_max_left _ _
  have htop : need i ≤ 43 := by unfold need; omega
  refine ⟨List.cons_ne_nil _ _,by omega,by decide,by decide,by decide,by decide,
    by decide +kernel,?_,by omega,?_,?_,?_,?_,?_,?_,?_,?_,fun h => (ordered h).elim,
    fun h => (ordered h).elim,?_,?_,?_,by decide,by decide⟩
  · simp [pair,first,rear,line,lo]
    split <;> omega
  · simp [levelsEq,pair,first,rear,line]
  · intro j hj
    rw [size] at hj
    interval_cases j <;> exact ⟨rfl,rfl⟩
  · change 0 < (10 : ℕ)
    decide
  · change (10 : ℕ) ≤ 16
    decide
  · change 2 * (43 : ℕ) ≤ 6 * (16-10) + 5 * 10
    decide
  · simp [rules]
  · simp [rules]
  · simp [rules]
  · simp [pair,first,rear,line]
    omega
  · intro j hj
    rw [size] at hj
    interval_cases j
    · change -(2 : ℤ)^27 ≤ need i ∧ need i ≤ 2^27
      omega
    · change -(2 : ℤ)^27 ≤ 7 ∧ (7 : ℤ) ≤ 2^27
      decide
    change -(2 : ℤ)^27 ≤ -1000 ∧ (-1000 : ℤ) ≤ 2^27
    decide
  intro j hj
  rw [size] at hj
  interval_cases j <;> change -(2 : ℤ)^27 ≤ 1000 ∧ (1000 : ℤ) ≤ 2^27 <;> decide

theorem rim (hT : KS.TableT) (hK : K16.TheoremK16) (full : J16.RX) {i : ℕ} (hi : i ≤ 74)
    (test : tryRing i = false) : Check i := by
  intro f
  have e : RimEv closedRow (specs i) (rules i) 52 82 2 := by
    refine ⟨rules i,256,[],true,?_,?_⟩
    · rw [same]
      exact safe i hi
    rw [same]
    intro t ht
    exact ⟨0,1,Nat.zero_le _,ht,test⟩
  have g : Rim.Fence (staged (specs i) (rules i)) 52 82 2 := by rw [same]; exact f
  exact runRim hK (fun q _ => Paid.whole hT hK full (by norm_num) q) g e

theorem split (hT : KS.TableT) (hK : K16.TheoremK16) (hRX : LimitedRX) (full : J16.RX)
    (head : Run 15) (rest : ∀ t, 1 ≤ t → t < 60 → ∃ a b, a ≤ t ∧ t < b ∧ range a b = false) :
    Paid.Third := by
  apply third hK hRX head
  intro i hi hu
  obtain ⟨a,b,l,r,e⟩ := rest (i-15) (by omega) (by omega)
  apply rim hT hK full hu
  have m : i-15 ∈ List.range' a (b-a) := by
    rw [List.mem_range'_1]
    omega
  by_contra x
  have y : range a b = true :=
    List.any_eq_true.mpr ⟨_,m,by rw [Nat.sub_add_cancel (by omega : 15 ≤ i)]; simpa using x⟩
  rw [e] at y
  contradiction

end SuperpermLowerBounds.Seven.Grade
