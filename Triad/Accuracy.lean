-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.TestTape

/-! Choose the tape size, dilution and initial band before the
alphabet grows. D is the requested precision in ternary digits. -/
namespace Barrier.Sampling
noncomputable section
open Finset
open scoped Classical
open Triad Lift
variable {g s t : ℕ} {U α : Type}
variable {L D S m n i h : ℕ}

-- Split the independent attempts into groups. Each group misses with probability at most one third.
def Amplified (S L t D : ℕ) : Prop :=
  ∃ w, w≤(2*S+63) ∧ 2*(2*L)^2*3 ≤ 3^w ∧
    t*3^(D+7) ≤ 3^(3^((2*S+63)-w))

theorem Amplified.increase (h : Amplified S L t D) (p : S≤m) :
    Amplified m L t D := by
  obtain ⟨w,a,b,c⟩ := h
  have q : 2*S+63 ≤ 2*m+63 := by omega
  exact ⟨w,a.trans q,b,c.trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right q w)))⟩

theorem Amplified.enough {j : ℕ} (a : L ≤ 3^j) (b : t ≤ 3^n)
    (fit : 2*j+3 ≤ (2*S+63)) (many : n+(D+7) ≤ 3^((2*S+63)-(2*j+3))) :
    Amplified S L t D := by
  refine ⟨2*j+3,fit,?_,?_⟩
  · have h (x : ℕ) : 2*(2*x)^2*3=24*x^2 := by ring
    rw [h, pow_add, Nat.mul_comm 2 j, pow_mul, Nat.mul_comm _ (3^3)]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left a _)
  · refine (Nat.mul_le_mul_right _ b).trans ?_
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) many

theorem Amplified.tuned (L t D : ℕ) :
    Amplified (31+t+L+D) L t D := by
  refine Amplified.enough (j:=L) (n:=t) (Nat.lt_pow_self (by decide)).le
    (Nat.lt_pow_self (by decide)).le (by omega) ?_
  exact le_trans (by omega) (Nat.lt_pow_self (by decide)).le

theorem Amplified.sharp (a : L≤3^51) (b : t≤3^269) : Amplified 24 L t 46 :=
  Amplified.enough a b (by decide) (by decide)

theorem mass_room {w : ℕ} (v : n≤m) (rate : 2*(2*L)^2*3 ≤ 3^w) :
    2*(2*(L:ℝ))^2*3*3^(2*n)≤3^(w+2*m) := by
  have b := Nat.mul_le_mul_right (3^(2*n)) rate
  rw [←pow_add] at b
  exact_mod_cast b.trans (Nat.pow_le_pow_right (by decide) (by omega : w+2*n≤w+2*m))

theorem grouped {p : ℝ} (_p₀ : 0≤p) (p₁ : p≤1) {w : ℕ}
    (scale : 3≤(((i+1)^4*3^(w+2*m):ℕ):ℝ)*p)
    (bound : w≤(2*S+63)) (major : t*3^(D+7)≤3^(3^((2*S+63)-w)))
    (law : ∀ a : ℕ, (1-p)^a*(a*p)≤1) :
    (1-p)^((i+1)^4*3^((2*S+63)+2*m))*(t*3^(D+7))≤1 := by
  let N := (i+1)^4*3^(w+2*m)
  let Z := 3^((2*S+63)-w)
  have nonneg : 0≤1-p := sub_nonneg.mpr p₁
  have strong : (1-p)^N*3≤1 :=
    (mul_le_mul_of_nonneg_left scale (pow_nonneg nonneg N)).trans (law N)
  have card : (i+1)^4*3^((2*S+63)+2*m)=N*Z := by
    unfold N Z
    rw [Nat.mul_assoc,←pow_add,show w+2*m+((2*S+63)-w)=(2*S+63)+2*m by omega]
  have u : (t:ℝ)*3^(D+7) ≤ 3^Z := by exact_mod_cast major
  rw [card,pow_mul]
  refine (mul_le_mul_of_nonneg_left u (pow_nonneg (pow_nonneg nonneg N) Z)).trans ?_
  rw [←mul_pow]
  exact pow_le_one₀ (by positivity) strong

theorem Amplified.loose {X : ℕ} (a : L ≤ 3^(26*X+D+9)) (b : t ≤ 3^(26*X+4)) :
    Amplified (26*X+X/2+2*D+12) L t D := by
  refine Amplified.enough a b (by omega) ?_
  have h := Nat.mul_le_mul_right (3^3) (Nat.lt_pow_self (n:=X+D+1) (by decide : 1<3)).le
  rw [←pow_add] at h
  exact le_trans (by omega) (h.trans (Nat.pow_le_pow_right (by decide) (by omega)))

def screen (D : ℕ) := 2+(D-46)

structure Accuracy (S L t D : ℕ) : Prop where
  start : 24≤S
  tape : 0<t
  budget : t≤3^(S+245)
  multiple : t=27*(t/27)
  dilute : 100≤L
  outside : 6*Cylinder.width (t/27)*3^(screen D)≤L
  enough : Amplified S L t D
  matchers : ∀ c : Color, (Cylinder.loss (t/27) c).card*3^(D+5)≤200*3^(t/27)

theorem tune (D : ℕ) : ∃ S L t, Accuracy S L t D := by
  obtain ⟨b,u,v⟩ := Cylinder.small_prob (D+5)
  let t := 27*b
  let L := 100+6*Cylinder.width b*3^(screen D)
  let S := 31+t+L+D
  have p : 24≤S := by unfold S;omega
  have q : t≤S+245 := by unfold S;omega
  have y : t/27=b := by unfold t;omega
  refine ⟨S,L,t,p,by unfold t;omega,q.trans (Nat.lt_pow_self (by decide)).le,by rw [y],
    by unfold L;omega,?_,Amplified.tuned L t D,?_⟩
  · rw [y];unfold L;omega
  intro c
  rw [y]
  exact (v c).le.trans (Nat.le_mul_of_pos_left _ (by decide))

structure Proportions (r : Rates) (L i : ℕ) : Prop where
  anchors : 1≤2*r.x
  share : 1≤2*(L:ℝ)*((i:ℝ)+1)^2*r.y
  hidden : L*r.z≤2

namespace Accuracy
variable (a : Accuracy S L t D)
include a
theorem small_mask {r : Rates} (e : Proportions r L i) :
    (Cylinder.width (t/27):ℝ)*(3*r.z)*3^(screen D)≤1 := by
  have b : 6*(Cylinder.width (t/27):ℝ)*3^(screen D)≤L := by exact_mod_cast a.outside
  have w := mul_le_mul_of_nonneg_right b r.outside
  linarith only [w,e.hidden]

theorem tiny (c : Color) : (Cylinder.loss (t/27) c).card*(1/(3:ℝ)^(t/27))*3^(D+5)≤200 := by
  have w : ((Cylinder.loss (t/27) c).card:ℝ)*3^(D+5)≤200*3^(t/27) := by exact_mod_cast a.matchers c
  rw [mul_one_div,mul_comm,←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

end Accuracy
end
end Barrier.Sampling
