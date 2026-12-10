import AlmanacDefs
import LB11.Cert

/-!
# Linking lemma: the Almanac template from the theorem of `LB11.Cert`

The development states its bounds with Pantone's `SuperpermutationBounds.Covers` (`Challenge.lean` of
github.com/jaypantone/superperm-upper-43-80). A word is a `List (Fin n)` in both vocabularies and its length
is `List.length` in both. This file proves that the two notions of superpermutation agree
(`covers_iff_isSuperpermutation`) and then the template
`lower_eleven : Almanac.LowerBoundAt 11 43917906`, from `SuperpermLowerBounds.covers_length_ge_43917906`.
The finite search behind it is evaluated by `native_decide` (`LB11.PartNN`).
-/

namespace LowerLinks

/-- Pantone's `Covers` is the Almanac's `IsSuperpermutation`. -/
theorem covers_iff_isSuperpermutation {n : Nat} (w : List (Fin n)) :
    SuperpermutationBounds.Covers w ↔ Almanac.IsSuperpermutation n w := by
  constructor
  · intro h p hnd hlen
    obtain ⟨u, v, huv⟩ := h p hlen hnd
    show ∃ s t, s ++ p ++ t = w
    exact ⟨u, v, huv.symm⟩
  · intro h p hlen hnd
    obtain ⟨u, v, huv⟩ : ∃ s t, s ++ p ++ t = w := h p hnd hlen
    exact ⟨u, v, huv.symm⟩

/-- **Every superpermutation on 11 symbols has at least 43,917,906 letters**, as the Almanac template. -/
theorem lower_eleven : Almanac.LowerBoundAt 11 43917906 := fun w hw =>
  SuperpermLowerBounds.covers_length_ge_43917906 w ((covers_iff_isSuperpermutation w).mpr hw)

end LowerLinks
