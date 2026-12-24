-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.TrackLengths

/-! An exponent of 2/21 suffices for the number of tracks. This makes
all eventual estimates integer power comparisons. -/
namespace Barrier.Lift.Growth
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring _root_.Barrier.Lift.Layout
open scoped Classical
set_option synthInstance.maxSize 4096
open Sampling
set_option exponentiation.threshold 8000
variable {n i j g S L A T D t M : ℕ} {q : ℝ}

theorem squeeze (v : 2^21≤T) : (T+1)^21≤T^22 := by
  have t : T+1≤2*T := by omega
  refine (Nat.pow_le_pow_left t 21).trans ?_
  rw [mul_pow,pow_succ' T 21]
  exact Nat.mul_le_mul_right _ v

-- Shifting the root lets the shortest admissible window pay for the
-- initial bucket without charging a premium for blocked exits.
theorem root_size (u : 3^100≤M) (v : M^21*3^197≤n^2) :
    ∃ T, M≤T ∧ T^21*3^197≤n^2 ∧ T=rootCount n ∧ n≤T^12 := by
  have f := nextPower n
  have a : M<Nat.find f := by
    by_contra t
    exact (Nat.find_spec f).not_ge
      ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (not_lt.mp t) 21)).trans v)
  let T := Nat.find f-1
  have l : M≤T := by unfold T;omega
  have w : n^2<(T+1)^21*3^197 := by
    rw [show T+1=Nat.find f by unfold T;omega]
    exact Nat.find_spec f
  refine ⟨T,l,not_lt.mp (Nat.find_min f (by unfold T;omega)),rfl,?_⟩
  have cap : 3^197 ≤ T^2 :=
    (by decide : 3^197 ≤ (3^100)^2).trans (Nat.pow_le_pow_left (u.trans l) _)
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  refine w.le.trans ((Nat.mul_le_mul (squeeze ((by decide : 2^21≤3^100).trans (u.trans l))) cap).trans ?_)
  rw [←pow_add,←pow_mul]

def required (S : ℕ) := 3^(14*(S-24)+105+240*min (S-24) 1)

structure WindowSize (S L n T : ℕ) : Prop where
  two : 2≤T
  room : required S≤T
  dilute : 100≤L
  diluted : (32*L)^2*3^2≤3^7*T
  square : T^21*3^197≤n^2
  height : T=rootCount n
  rate : (n:ℝ)^4*rejection S^T≤1
  single : ∀ m : ℕ, T≤m → (m:ℝ)^80*(20/21)^m≤1

theorem WindowSize.small (a : WindowSize S L n T) : L≤T := by
  have z := a.diluted
  rw [mul_pow] at z
  have q : L≤L^2 := Nat.le_self_pow (by decide) _
  omega

theorem WindowSize.lower (a : WindowSize S L n T) : T^10≤n := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [←pow_mul]
  have p := a.two
  exact (Nat.pow_le_pow_right (by omega : 0<T) (by decide : 10*2≤21)).trans
    ((Nat.le_mul_of_pos_right _ (by decide : 0<3^197)).trans a.square)

theorem windows (S : ℕ) (v : 100≤L) :
    ∃ K, ∀ n : ℕ, K≤n → ∃ T, WindowSize S L n T := by
  obtain ⟨q,h⟩ := rejection_bounds S
  obtain ⟨r,t⟩ := exponential_decay 48 q h
  obtain ⟨w,p⟩ := exponential_decay 80 (by norm_num : (0:ℝ)≤20/21) (by norm_num)
  let M := 3^100+required S+(32*L)^2*3^2+r+w
  refine ⟨M^21*3^197,fun n a => ?_⟩
  have high := a.trans (Nat.le_self_pow (by decide : 2≠0) _)
  obtain ⟨T,u,l,eq,b⟩ := root_size (by unfold M;omega : 3^100≤M) high
  unfold M at u
  refine ⟨T,by omega,by omega,v,by omega,l,eq,?_,fun j z => p j (by omega)⟩
  have c : (n:ℝ)≤(T:ℝ)^12 := by exact_mod_cast b
  have f := pow_le_pow_left₀ (by positivity) c 4
  rw [←pow_mul] at f
  exact (mul_le_mul_of_nonneg_right f (pow_nonneg q T)).trans (t T (by omega))

end
end Barrier.Lift.Growth
