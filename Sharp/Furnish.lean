import Sharp.Address

open Finset
namespace TwoErasures

variable {t d h s D : ℕ}

open Sweep.Grid

def blocks (t d h z : ℕ) (j : Fin t) (u : Fin d) : ℤ :=
  point h (t*d) z (finProdFinEquiv (j,u))

theorem blocks_inj (p : 0<h) {x y : ℕ} (a : x<h^(t*d)) (b : y<h^(t*d))
    (e : ∀ j i, blocks t d h x j i = blocks t d h y j i) : x=y := by
  apply point_inj p a b
  funext u
  obtain ⟨⟨j,i⟩,rfl⟩ := (@finProdFinEquiv t d).surjective u
  exact e j i

def address (t d h s : ℕ) : Hamming (t+2) s d :=
  fun j i u => redundant (fun v => blocks t d h (fold i) v u) j

def height (t h : ℕ) := (t+2)^2*h

def pilot (t : ℕ) := 4*(t+2)^2+1

theorem address_small (p : 0<h) (j : Fin (t+2)) (i : Fin s) :
    Small (height t h) (address t d h s j i) := by
  intro u
  unfold height address
  push_cast
  apply redundant_bound _ _ (by positivity)
  intro v
  unfold blocks
  have := bounds p (fold i) (finProdFinEquiv (v,u))
  exact (abs_of_nonneg this.1).le.trans this.2.le

theorem address_sep (p : 0<h) (c : s≤h^(t*d)) :
    Separated (address t d h s) := by
  intro x a i j e
  apply fold_inj
  apply blocks_inj p ((fold_lt x).trans_le c) ((fold_lt a).trans_le c)
  intro v u
  have eq := repair (fun r => blocks t d h (fold x) r u)
    (fun r => blocks t d h (fold a) r u) i j (fun l g k => congrFun (e l g k) u)
  exact congrFun eq v

theorem address_near (p : 0<h) (c : s≤h^(t*d)) {a b : Fin s} (w : Next a b) :
    Near (pilot t) (address t d h s) (address t d h s) a b := by
  intro j u
  unfold address pilot
  rw [redundant_sub]
  push_cast
  have B (v : Fin t) : |blocks t d h (fold b) v u - blocks t d h (fold a) v u| ≤ 2 :=
    point_near p (finProdFinEquiv (v,u)) ((fold_lt a).trans_le c) ((fold_lt b).trans_le c)
      (fold_near w).1 (fold_near w).2
  have E := redundant_bound ((fun r => blocks t d h (fold b) r u) -
    (fun r => blocks t d h (fold a) r u)) 2 (by decide) B j
  linarith only [E]

def journey (t d h : ℕ) : Walk t d := fun j z => blocks t d h z.toNat j

def furnish (p : 0<h) (c : s≤h^(t*d)) (cap : D<h^((t+2)*d)) :
    Kit (t+2) s d D (height t h) (pilot t) := by
  refine ⟨address t d h s,address t d h s,journey (t+2) d h,by omega,address_small p,
    address_small p,?_,address_sep p c,address_sep p c,?_,?_⟩
  · intro j z i
    unfold journey blocks height
    have b := bounds p z.toNat (finProdFinEquiv (j,i))
    apply (abs_of_nonneg b.1).le.trans
    push_cast
    exact b.2.le.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by omega)))
  · intro j z lo hi u
    unfold journey blocks
    rw [show (z+1).toNat = z.toNat+1 by omega]
    exact point_step p _ _ (by omega)
  · intro x y x0 x1 y0 y1 eq
    have := blocks_inj (t:=t+2) (d:=d) p (x:=x.toNat) (y:=y.toNat)
      (by omega) (by omega) (fun j i => congrFun (eq j) i)
    omega
end TwoErasures
