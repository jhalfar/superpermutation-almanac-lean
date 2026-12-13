import Sharp.Center

open Finset
namespace TwoErasures

variable {d s T : ℕ}

def Small (U : ℕ) (p : Vec d) : Prop := ∀ i, |p i| ≤ (U:ℤ)

def firstSize (T U : ℕ) := (4*T+1)*U
def secondSize (T U d : ℕ) := (4*T+2)*d*U^2
def modulus (L : ℕ) := 8*L+1

theorem turn_small (j : Fin T) (z : ℤ) : |ramp j z| ≤ (T:ℤ) := by
  obtain ⟨le,lt⟩ := ramp_bounds j z
  exact (abs_of_nonneg le).le.trans lt.le

theorem line_small {U : ℕ} (j : Fin T) (x n : Vec d)
    (hx : Small U x) (hn : Small U n) (z : ℤ) (i : Fin d) :
    |head x n (ramp j z) i| ≤ (firstSize T U : ℤ) := by
  have hi := mul_le_mul (turn_small j z) (hx i) (abs_nonneg _) (by positivity)
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (by decide : (0:ℤ) ≤ 4)]
  unfold firstSize
  push_cast
  linarith [hn i]

theorem prod_small {U : ℕ} (x n : Vec d) (hx : Small U x) (hn : Small U n) :
    |inner x n| ≤ d*(U:ℤ)^2 := by
  have h (i : Fin d) : |x i*n i| ≤ (U:ℤ)^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (hx i) (hn i) (abs_nonneg _) (by positivity)
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_sum (s:=univ) (fun i _ => h i)

theorem quad_small {U : ℕ} (j : Fin T) (x n : Vec d)
    (hx : Small U x) (hn : Small U n) (z : ℤ) :
    |tail x n (ramp j z)| ≤ (secondSize T U d : ℤ) := by
  have hs : |square x| ≤ d*(U:ℤ)^2 := by simpa [inner,square,sq] using prod_small x x hx hx
  have hi := mul_le_mul (turn_small j z) hs (abs_nonneg _) (by positivity)
  unfold tail secondSize
  apply (abs_add_le _ _).trans
  simp only [abs_mul,abs_of_nonneg (by decide : (0:ℤ) ≤ 4),abs_of_nonneg (by decide : (0:ℤ) ≤ 2)]
  push_cast
  linarith only [prod_small x n hx hn,hi]

variable {g h v w : Vec s} {x a y b : Fin s} {u : ℤ}

theorem lift_small {L : ℕ} (z : ℤ) (cast : (z : ZMod (modulus L))=0)
    (bound : |z|≤8*(L:ℤ)) : z=0 := by
  apply Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp cast)
  unfold modulus
  omega

theorem Move.lift_turn (m : Move g h x a u) (j : Fin T)
    (e : (agg (turn j) g : ZMod (modulus T)) = ↑(agg (turn j) h)) :
    change (turn j) g h=0 := by
  refine lift_small (L:=T) _ ?_ ?_
  · simp [change,e]
  · have hb := m.bounded (turn j) (fun i => turn_small j (g i)) (fun i => turn_small j (h i))
    omega

theorem pair_lift {L : ℕ} (m : Move g h x a u) (n : Move v w y b u)
    (f f' : Fin s → ℤ → ℤ)
    (h1 : ∀ i, |f i (g i)| ≤ (L:ℤ)) (h2 : ∀ i, |f i (h i)| ≤ (L:ℤ))
    (h3 : ∀ i, |f' i (v i)| ≤ (L:ℤ)) (h4 : ∀ i, |f' i (w i)| ≤ (L:ℤ))
    (e : ((agg f g - agg f' w:ℤ) : ZMod (modulus L)) = ↑(agg f h-agg f' v)) :
    change f g h + change f' v w = 0 := by
  apply lift_small (L:=L)
  · rw [show change f g h + change f' v w = (agg f h-agg f' v)-(agg f g-agg f' w) by unfold change; ring]
    simp only [Int.cast_sub,e,sub_self]
  · linarith only [m.bounded f h1 h2,n.bounded f' h3 h4,abs_add_le (change f g h) (change f' v w)]

abbrev Patch (T U d : ℕ) :=
  ZMod (modulus T) × ZMod (modulus T) ×
  (Fin d → ZMod (modulus (firstSize T U))) × ZMod (modulus (secondSize T U d))

def patch (U : ℕ) (j : Fin T) (P Q : Points s d) (N : Path d) (g w : Vec s) : Patch T U d :=
  (↑(agg (turn j) g), ↑(agg (turn j) w),
    (fun l => ↑(agg (line j P N l) g-agg (line j Q 0 l) w)),
    ↑(agg (quad j P N) g-agg (quad j Q 0) w))

theorem small_zero (U : ℕ) : Small U (0:Vec d) := by
  intro i
  simp

theorem decode_patch {U : ℕ} (j : Fin T) (P Q : Points s d) (N : Path d)
    (xs : ∀ i, Small U (P i)) (ys : ∀ i, Small U (Q i))
    (ns : ∀ z, Small U (N z))
    (m : Move g h x a u) (n : Move v w y b u)
    (r : patch U j P Q N g w = patch U j P Q N h v) :
    Exact j P Q N g h v w := by
  simp only [patch,Prod.mk.injEq] at r
  refine ⟨m.lift_turn j r.1,n.lift_turn j r.2.1.symm,?_,?_⟩
  · intro l
    exact pair_lift m n (line j P N l) (line j Q 0 l)
      (fun i => line_small j _ _ (xs i) (ns (g i)) _ l)
      (fun i => line_small j _ _ (xs i) (ns (h i)) _ l)
      (fun i => line_small j _ _ (ys i) (small_zero _) _ l)
      (fun i => line_small j _ _ (ys i) (small_zero _) _ l) (congrFun r.2.2.1 l)
  · exact pair_lift m n (quad j P N) (quad j Q 0)
      (fun i => quad_small j _ _ (xs i) (ns (g i)) _)
      (fun i => quad_small j _ _ (xs i) (ns (h i)) _)
      (fun i => quad_small j _ _ (ys i) (small_zero _) _)
      (fun i => quad_small j _ _ (ys i) (small_zero _) _) r.2.2.2
end TwoErasures
