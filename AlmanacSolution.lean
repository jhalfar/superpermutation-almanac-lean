import AlmanacDefs
import SevenLower27

namespace AlmanacSubmission

/-- Every superpermutation on 7 symbols has length at least 5,901. -/
theorem lower_seven : Almanac.LowerBoundAt 7 5901 :=
  SuperpermLowerBounds.Seven.Prefix.Grid.lower_seven

end AlmanacSubmission
