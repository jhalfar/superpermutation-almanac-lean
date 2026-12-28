import Fast7.Wind

/- Break ties between three bands of positive adjusted weights.
   Weight zero keeps the original marker. -/
namespace SuperpermLowerBounds.Seven.Ports.Wind

def triple (y : Int) := 3 * steep y + if y < 0 then ((96+y)*3)/97 else 0

theorem triple_inc {i j : Int} (le : i ≤ j) : triple i ≤ triple j := by
  by_cases eq : i = j
  · subst j
    exact Int.le_refl _
  have := gain le
  have p := knot_min le
  unfold triple steep
  repeat' first | omega | split

def p3 : Scale := ⟨36,15,0,triple,triple_inc,by decide⟩

end SuperpermLowerBounds.Seven.Ports.Wind
