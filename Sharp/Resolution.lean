-- Adapted from Jakub Halfar's L-0046 for the intermediate range. See NOTICE.
import Sharp.Lifting

open Finset
namespace TwoErasures

namespace QuotientGrid

variable {d s l h m L E p D : ℕ}

variable {g h v w : Vec s} {x a y b : Fin s} {u : ℤ}

def pilotSize (d : ℕ) := 2*(2*d+1)

structure Scheme (s d l L E D : ℕ) where
  P : Points s d
  t : Vec s
  N : Path d
  pos : 0 < l
  pilot : pilotSize d ∣ L
  address : 4*l ∣ L
  quot : E ∣ L
  lift : 2*d*l^2 < E
  index : ∀ i, box l (P i)
  bit : ∀ i, 0 ≤ t i ∧ t i ≤ 1
  injective : ∀ x a, P x=P a → t x=t a → x=a
  near : ∀ a b, Next a b → square (P b-P a) ≤ 1
  image : ∀ z, box (2*l) (N z)
  step : ∀ z, 0 ≤ z → z+1 ≤ (D:ℤ) → square (N (z+1)-N z) ≤ 1
  recover : ∀ z y, 0 ≤ z → z ≤ (D:ℤ) → 0 ≤ y → y ≤ (D:ℤ) →
    (L:ℤ) ∣ y-z → N y=N z → y=z

def Scheme.weight (K : Scheme s d l L E D) : Vec s := fun i => check (K.P i) (K.t i)

abbrev Shade (d l L E : ℕ) := ZMod L × ZMod (pilotSize d) × ZMod (pilotSize d) ×
  (Fin d → ZMod (4*l)) × ZMod E

def Scheme.color (K : Scheme s d l L E D) (g w : Vec s) : Shade d l L E :=
  (↑(agg (fun _ z => z) g), ↑(agg (fun i z => z*K.weight i) g),
   ↑(agg (fun i z => z*K.weight i) w),
   (fun i => ↑(combined (fun j => K.P j i) (fun _ z => K.N z i) g w)),
   ↑(combined (fun i => square (K.P i)) (fun i z => 2*inner (K.P i) (K.N z)) g w))

theorem Scheme.check_at (K : Scheme s d l L E D)
    (key : (pilotSize d:ℤ) ∣ K.weight x - K.weight a) :
    K.t x=K.t a ∧ (2*(d:ℤ)+1) ∣ syn (K.P x) - syn (K.P a) := by
  apply same_check (K.bit x) (K.bit a)
  simpa only [pilotSize,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,Scheme.weight] using key

theorem local_step (K : Scheme s d l L E D)
    (vg : Valid D g) (vh : Valid D h) (m : Move g h x a u) :
    square (noise K.N g h x a) ≤ 1 := by
  unfold noise
  split
  · simp
  · rename_i ne
    rw [m.step ne]
    exact K.step _ (vg x).1 ((m.step ne) ▸ (vh x).2)
#print axioms TwoErasures.QuotientGrid.local_step

theorem decode (K : Scheme s d l L E D)
    (vg : Valid D g) (vh : Valid D h) (m : Move g h x a u) (n : Move v w y b u)
    (ab : Next a b) (color : K.color g w=K.color h v) : g=h ∧ v=w := by
  simp only [Scheme.color,Prod.mk.injEq] at color
  obtain ⟨eq₀,eq₁,eq₂,eq₃,eq₄⟩ := color
  have mass := m.scalar eq₀
  have stamp : (pilotSize d:ℤ) ∣ 1+u := dvd_trans (by exact_mod_cast K.pilot) mass
  have addr : ((4*l:ℕ):ℤ) ∣ 1+u := dvd_trans (by exact_mod_cast K.address) mass
  have left := K.check_at (m.residue K.weight stamp eq₁.symm)
  have right := K.check_at (n.residue K.weight stamp eq₂)
  have st := local_step K vg vh m
  have vec := unroll_linear (K.index a) (K.index b) (K.index x) (K.index y) st
    (K.image (h a)) (K.image (g a)) (linear_dvd m n K.P K.N addr (congrFun eq₃))
  have residue : (E:ℤ) ∣ 1+u := dvd_trans (by exact_mod_cast K.quot) mass
  have exactEnergy := narrow_energy (K.index a) (K.index b) (K.index x) (K.index y)
    st K.lift vec (quadratic_dvd m n K.P K.N residue eq₄)
  obtain ⟨X,Y⟩ := decode_energy st (K.near a b ab) left.2 right.2 exactEnergy
  have ex := K.injective x a X left.1
  have ey := K.injective y b Y right.1
  subst x y
  simp [noise] at vec
  have delta : h a-g a=1+u := by simpa using m a
  have same := K.recover _ _ (vg a).1 (vg a).2 (vh a).1 (vh a).2 (delta.symm ▸ mass)
    (sub_eq_zero.mp vec)
  have u0 : 1+u=0 := by omega
  exact ⟨(m.finish same).symm, (n.finish (sub_eq_zero.mp (by simpa [u0] using n b))).symm⟩
#print axioms TwoErasures.QuotientGrid.decode
end QuotientGrid
end TwoErasures
