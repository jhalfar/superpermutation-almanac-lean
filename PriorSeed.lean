import PriorSteps
import Seven.Frame

/- In the independent proof the five small seeds take the place of
   Theorem K. Extend D16 using the first link and the established rows. -/
namespace SuperpermLowerBounds.Seven.Ports.Prior
open T5901 K16
open PS (capF SeqCapLt)

theorem seeded (seed : Seeds)
    (k0 : K0) (k1 : K1) (k2 : K2) (k3 : K3) (k4 : K4) : UpTo 5 := by
  have E0 : UpTo 0 := fun j h => absurd h (Nat.not_lt_zero j)
  have e0 : Floor 0 := k0 (lowE 0 96 E0 (by decide)) (seed.s0 E0)
  have E1 := extendRows E0 e0
  have e1 : Floor 1 := k1 (lowE 1 90 E1 (by decide)) (seed.s1 E1)
  have E2 := extendRows E1 e1
  have e2 : Floor 2 := k2 (lowE 2 84 E2 (by decide)) (seed.s2 E2)
  have E3 := extendRows E2 e2
  have e3 : Floor 3 := k3 (lowE 3 78 E3 (by decide)) (seed.s3 E3)
  have E4 := extendRows E3 e3
  have e4 : Floor 4 := k4 (lowE 4 72 E4 (by decide)) (seed.s4 E4)
  have E5 := extendRows E4 e4
  exact E5

theorem following (E5 : UpTo 5) (k5 : K5) : UpTo 6 := by
  have p5 : SeqCapLt 7 5 (capF D16tab 5) 38 :=
    above (s:=4) E5 (by decide) (by decide) (by decide +kernel)
  have e5 : Floor 5 :=
    capWeaken (k5 (under E5 Utab5 66 (by decide) (by decide +kernel))
      (capWeaken p5 (by decide) (by decide +kernel))) (by decide) (by decide +kernel)
  have E6 := extendRows E5 e5
  exact E6

end SuperpermLowerBounds.Seven.Ports.Prior
