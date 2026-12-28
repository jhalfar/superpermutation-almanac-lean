import Seven.Base

/- Small, integral changes to the price at adjusted weights 12 through 48.
   The same diagram and validation apply to these profiles. -/
namespace SuperpermLowerBounds.Seven.Ports.Wind

def knot (y : Int) : Int := max 0 (min (-y-12) (48+y))

theorem knot_min {i j : Int} (le : i ≤ j) :
    knot i ≤ knot j + (j-i) := by
  unfold knot
  omega

theorem gain {i j : Int} (le : i ≤ j) :
    Seven.compare i + 8*(j-i) ≤ Seven.compare j := by
  unfold Seven.compare Seven.angle
  repeat' first | omega | split

def steep (y : Int) := Seven.compare y + (5*knot y + 1)/3

end SuperpermLowerBounds.Seven.Ports.Wind
