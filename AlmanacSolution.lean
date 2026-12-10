-- A lower bound for 11 symbols from Theorem C (proofs/lean/lower of github.com/jhalfar/superpermutations), with
-- the certificate 11 1305 73848 13982; its finite search is evaluated by native_decide in a compiled engine.
-- The linking lemma is in LowerLinks.lean.
import AlmanacDefs
import LowerLinks

namespace AlmanacSubmission

/-- Every superpermutation on 11 symbols has length at least 43,917,906. -/
theorem lower_eleven : Almanac.LowerBoundAt 11 43917906 := LowerLinks.lower_eleven

end AlmanacSubmission
