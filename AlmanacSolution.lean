-- A lower bound for 7 symbols, from proofs/lean/n7 of github.com/jhalfar/superpermutations (the proof of
-- 5,899). Its twelve searches are evaluated by the kernel, with no native_decide: F0 to F3 and FR in Search/, F4, F5 and
-- FF0 to FF4 in Cert/. The linking lemma is in LowerLinks.lean.
import AlmanacDefs
import LowerLinks

namespace AlmanacSubmission

/-- Every superpermutation on 7 symbols has length at least 5,899. -/
theorem lower_seven : Almanac.LowerBoundAt 7 5899 := LowerLinks.lower_seven

end AlmanacSubmission
