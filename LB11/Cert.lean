import LowerBounds.SSound
import LowerBounds.SRun
import LowerBounds.SModel
import LowerBounds.SBridgeTheoremC
import LB11.Final
import LB11.Part00
import LB11.Part01
import LB11.Part02
import LB11.Part03
import LB11.Part04
import LB11.Part05
import LB11.Part06
import LB11.Part07
import LB11.Part08
import LB11.Part09
import LB11.Part10
import LB11.Part11
import LB11.Part12
import LB11.Part13
import LB11.Part14
import LB11.Part15

/-!
# The certificate `11 1305 73848 13982` of Theorem C: every superpermutation on 11 symbols has at least
43,917,906 letters

The window search `S.search 11 110551 27964 195748 223712 73848 10000` of `SSearch.lean` is false: the compiled
engine returns `true` on each of its 16 parts (`LB11.PartNN`, `native_decide`), and `E11.search_false_of_parts`
(`LB11.Final`, checked by the kernel) turns that into the statement about `S.search`. The rest is the chain of
the lower-bound development: `S.wstatement_of_search` with the run check `S.runSearch_11`,
`modelStatement_of_wstatement`, and Theorem C (`covers_length_ge_boundC_of_model`).
-/

namespace SuperpermLowerBounds

open Hunter PreimageChain SuperpermutationBounds

/-- The search of the certificate finds no violating window (16 native parts). -/
theorem search_11_1305_73848_13982 : S.search 11 110551 27964 195748 223712 73848 10000 = false :=
  E11.search_false_of_parts 110551 27964 195748 223712 73848 10000 8500 16 (by decide) (by decide) (by decide)
    (fun j hj => by
      match j, hj with
      | 0, _ => exact E11.part_00
      | 1, _ => exact E11.part_01
      | 2, _ => exact E11.part_02
      | 3, _ => exact E11.part_03
      | 4, _ => exact E11.part_04
      | 5, _ => exact E11.part_05
      | 6, _ => exact E11.part_06
      | 7, _ => exact E11.part_07
      | 8, _ => exact E11.part_08
      | 9, _ => exact E11.part_09
      | 10, _ => exact E11.part_10
      | 11, _ => exact E11.part_11
      | 12, _ => exact E11.part_12
      | 13, _ => exact E11.part_13
      | 14, _ => exact E11.part_14
      | 15, _ => exact E11.part_15
      | j + 16, h => exact absurd h (by omega))

/-- `c = 1305/13982`, `b = 73848/13982` on 11 symbols. -/
theorem wstatement_11_1305_73848_13982 : S.WStatement 11 1305 73848 13982 :=
  S.wstatement_of_search (A := 110551) (q2 := 27964) (C1 := 195748) (C2 := 223712) (fuel := 10000)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    S.runSearch_11 search_11_1305_73848_13982

theorem modelStatement_11_1305_73848_13982 : ModelStatement 11 1305 73848 13982 :=
  modelStatement_of_wstatement wstatement_11_1305_73848_13982

theorem conditionsC_11_1305_73848_13982 : ConditionsC 11 1305 73848 13982 :=
  ⟨by decide, by decide, by decide, by decide⟩

theorem boundC_11_1305_73848_13982 : boundC 11 1305 73848 13982 = 43917906 := by decide

/-- Every word over 11 symbols that contains every permutation of the symbols as a factor has at
least 43,917,906 letters. -/
theorem covers_length_ge_43917906 : ∀ w : List (Fin 11), Covers w → 43917906 ≤ w.length :=
  boundC_11_1305_73848_13982 ▸ covers_length_ge_boundC_of_model (by decide)
    conditionsC_11_1305_73848_13982 modelStatement_11_1305_73848_13982

end SuperpermLowerBounds
