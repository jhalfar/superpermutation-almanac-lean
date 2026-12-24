-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.TrackReady

/-! Integral track lengths and a uniform bound on their sum. -/
namespace Barrier.Lift.Growth
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring _root_.Barrier.Lift.Layout
open scoped Classical
set_option synthInstance.maxSize 4096
open Sampling
variable {n i j g S L A T D t M : ℕ} {q : ℝ}

def divisor (L i : ℕ) := L*(i+1)^2
def prior (n L i : ℕ) := n/divisor L i

-- Count tracks by comparing the twenty-first power to a rescaled square.
theorem nextPower (n : ℕ) : ∃ t : ℕ, n^2 < t^21 * 3^197 := by
  refine ⟨n^2+1,lt_of_lt_of_le (Nat.lt_succ_self (n^2)) ?_⟩
  exact (Nat.le_self_pow (by decide : 21≠0) _).trans
    (Nat.le_mul_of_pos_right _ (by decide : 0<3^197))

def rootCount (n : ℕ) := Nat.find (nextPower n) - 1
def charge (n i : ℕ) := min (phase i) (Nat.sqrt (6*rootCount n/7))
def amount (n L i : ℕ) := prior n L (charge n i)
def spent (n L T : ℕ) := ∑ i∈range T, amount n L i
def standard (n L T : ℕ) := ∑ i∈range T, prior n L i

theorem spent_succ (n L i : ℕ) :
    spent n L (i+1)=spent n L i+amount n L i := sum_range_succ _ _

theorem spent_mono (n L : ℕ) : Monotone (spent n L) :=
  monotone_nat_of_le_succ (fun i => by rw [spent_succ];omega)

theorem standard_succ (n L i : ℕ) :
    standard n L (i+1)=standard n L i+prior n L i := sum_range_succ _ _

theorem pay_label (n L i : ℕ) (h : 1 ≤ i) :
    4*L*prior n L i*(i+1)*(i+2) ≤ 6*n := by
  have v : L*(i+1)^2*prior n L i≤n := Nat.mul_div_le n _
  calc
    _ = L*prior n L i*(i+1)*(4*(i+2)) := by ring
    _ ≤ L*prior n L i*(i+1)*(6*(i+1)) := Nat.mul_le_mul_left _ (by omega)
    _ = 6*(L*(i+1)^2*prior n L i) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ v

theorem standard_precise (n L T : ℕ) (p : 1 ≤ T) :
    4*L*standard n L T*(T+1) ≤ n*(7*T+1) := by
  induction T,p using Nat.le_induction
  · have v : L*(0+1)^2*prior n L 0 ≤ n := Nat.mul_div_le n _
    rw [standard_succ]
    simp only [standard,range_zero,sum_empty,zero_add,one_pow,mul_one] at v ⊢
    rw [mul_assoc 4 L]
    omega
  rename_i i pos ih
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos i)
  rw [standard_succ]
  have u := Nat.mul_le_mul_right (i+2) ih
  have a := Nat.add_le_add u (pay_label n L i pos)
  apply le_trans _ (a.trans ?_) <;> exact le_of_eq (by simp only [Nat.succ_eq_add_one];ring)

theorem standard_le (n L T : ℕ) : 4*L*standard n L T ≤ 7*n := by
  by_cases z : T = 0
  · simp [standard,z]
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos T)
  refine (standard_precise n L T (by omega)).trans ?_
  rw [mul_comm 7 n,mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

theorem phase_charge (n L i : ℕ) :
    amount n L i ≤ prior n L (phase i)+prior n L (Nat.sqrt (6*rootCount n/7)) := by
  unfold amount charge
  rcases Nat.le_total (phase i) (Nat.sqrt (6*rootCount n/7)) with l|r
  · rw [min_eq_left l]
    omega
  rw [min_eq_right r]
  omega

def extras (n L T : ℕ) := ∑ i∈range T, prior n L (stair i)

theorem stair_cost (n L i : ℕ) :
    L*prior n L (stair i)*(stairHeight*stairSpan+i)*(stairHeight*stairSpan+i+1) ≤ n*stairSpan^2 := by
  have b : L*(stair i+1)^2*prior n L (stair i) ≤ n := Nat.mul_div_le _ _
  have f : stairHeight*stairSpan+i+1 ≤ (stair i+1)*stairSpan := by
    have d := Nat.mod_add_div i stairSpan
    have r := Nat.mod_lt i stairSpan_pos
    rw [stair,add_mul,add_mul,one_mul,Nat.mul_comm (i/stairSpan)]
    omega
  calc
    _ ≤ L*prior n L (stair i)*((stair i+1)*stairSpan)*((stair i+1)*stairSpan) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_of_succ_le f)) f
    _ = L*(stair i+1)^2*prior n L (stair i)*stairSpan^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ b

theorem extras_paid (n L T : ℕ) :
    stairHeight*L*extras n L T*(stairHeight*stairSpan+T) ≤ T*n*stairSpan := by
  induction T
  · simp [extras]
  rename_i i ih
  have pos : 0<stairHeight*stairSpan+i := by
    have := stairSpan_pos
    have := stairHeight_pos
    positivity
  apply Nat.le_of_mul_le_mul_right _ pos
  have f := Nat.mul_le_mul_right (stairHeight*stairSpan+i+1) ih
  have g := Nat.mul_le_mul_left stairHeight (stair_cost n L i)
  have y : extras n L (i+1)=extras n L i+prior n L (stair i) := sum_range_succ _ _
  rw [y]
  refine le_trans ?_ ((Nat.add_le_add f g).trans ?_) <;> exact le_of_eq (by ring)

theorem extras_le (n L T : ℕ) : 6*L*extras n L T ≤ 5*n := by
  apply Nat.le_of_mul_le_mul_right _ stairSpan_pos
  have pos : 0<stairHeight*stairSpan+T :=
    Nat.add_pos_left (Nat.mul_pos stairHeight_pos stairSpan_pos) _
  apply Nat.le_of_mul_le_mul_right _ pos
  have scale : 6*stairSpan = 5*stairHeight := by decide
  calc
    _ = 5*(stairHeight*L*extras n L T*(stairHeight*stairSpan+T)) := by
      conv => rhs; rw [←mul_assoc,←mul_assoc,←mul_assoc,←scale]
      ring
    _ ≤ 5*(T*n*stairSpan) := Nat.mul_le_mul_left _ (extras_paid _ _ _)
    _ = 5*n*stairSpan*T := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

theorem spent_charge (n L T : ℕ) :
    spent n L T ≤ extras n L T + T*prior n L (Nat.sqrt (6*rootCount n/7)) := by
  induction T
  · simp [spent,extras]
  rename_i i ih
  have y : extras n L (i+1)=extras n L i+prior n L (stair i) := sum_range_succ _ _
  rw [spent_succ,Nat.succ_mul i,y]
  have z := phase_charge n L i
  rw [phase] at z
  omega

theorem single_extra (n L T : ℕ) :
    6*L*(T*prior n L (Nat.sqrt (6*T/7))) ≤ 7*n := by
  let j := Nat.sqrt (6*T/7)
  have f : 6*T/7 < (j+1)^2 := by rw [pow_two]; exact Nat.lt_succ_sqrt _
  have e : 6*T ≤ 7*(j+1)^2 := by omega
  calc
    _ = L*(6*T)*prior n L j := by unfold j; ring
    _ ≤ L*(7*(j+1)^2)*prior n L j := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e)
    _ = 7*(L*(j+1)^2*prior n L j) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_div_le n _)

theorem spent_le (n L T : ℕ) (u : T=rootCount n) : L*spent n L T ≤ 2*n := by
  subst T
  have v := Nat.mul_le_mul_left (6*L) (spent_charge n L (rootCount n))
  rw [mul_add,mul_assoc] at v
  have f := extras_le n L (rootCount n)
  have c := single_extra n L (rootCount n)
  omega

theorem reserve_le (p : 100≤L) (n T : ℕ) (u : T=rootCount n) :
    98*n ≤ 100*(n-spent n L T) := by
  have q := (Nat.mul_le_mul_right _ p).trans (spent_le n L T u)
  omega

theorem enough_anchors (p : 100≤L) (v : 2≤n) (T : ℕ) (u : T=rootCount n) :
    spent n L T < n := by
  have := reserve_le p n T u
  omega

theorem charge_sharp (u : T=rootCount n) (p : 1000000≤T) (i : ℕ) :
    200*(charge n i+1)^2 ≤ 173*T := by
  let k := Nat.sqrt (6*T/7)
  have e : charge n i ≤ k := by
    unfold charge
    rw [←u]
    exact min_le_right _ _
  have f : k^2 ≤ 6*T/7 := by rw [pow_two]; exact Nat.sqrt_le _
  have d : 1000*k≤T := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    rw [mul_pow, pow_two T]
    exact Nat.mul_le_mul p (by omega)
  refine (Nat.mul_le_mul_left 200 (Nat.pow_le_pow_left (Nat.succ_le_succ e) 2)).trans ?_
  rw [show (k+1)^2=k^2+2*k+1 by ring]
  omega

theorem charge_sq (u : T=rootCount n) (p : 2≤T) (i : ℕ) :
    (charge n i+1)^2 ≤ 16*T := by
  have e : charge n i ≤ Nat.sqrt (6*T/7) := by
    unfold charge
    rw [←u]
    exact min_le_right _ _
  have f : (Nat.sqrt (6*T/7))^2 ≤ 6*T/7 := by rw [pow_two]; exact Nat.sqrt_le _
  have b : (charge n i)^2 ≤ T := (Nat.pow_le_pow_left e 2).trans (by omega)
  have c : charge n i ≤ T := (Nat.le_self_pow (by decide : 2≠0) _).trans b
  rw [show (charge n i+1)^2=(charge n i)^2+2*charge n i+1 by ring]
  omega

theorem spend_share (h : 0<divisor L i) (v : 4*divisor L i^2≤n) :
    n≤2*L*(i+1)^2*prior n L i := by
  have t := Nat.lt_div_mul_add (a:=n) h
  have e : divisor L i≤divisor L i^2 := by
    rw [pow_two];exact Nat.le_mul_of_pos_left _ h
  rw [mul_assoc 2 L,prior]
  change n≤2*divisor L i*(n/divisor L i)
  rw [mul_assoc,Nat.mul_comm (divisor L i)]
  omega

theorem resident_square (h : 0<divisor L i) (v : 4*divisor L i^2≤n) (a : 2≤n) :
    n≤prior n L i^2 := by
  have q := Nat.pow_le_pow_left (spend_share h v) 2
  have w : n*n≤n*prior n L i^2 := by
    calc
      _ = n^2 := (sq _).symm
      _ ≤ _ := q
      _ = 4*divisor L i^2*prior n L i^2 := by unfold divisor;ring
      _ ≤ _ := Nat.mul_le_mul_right _ v
  exact Nat.le_of_mul_le_mul_left w (by omega)

end
end Barrier.Lift.Growth
