# Notice

Sources of the Lean proof that every superpermutation on 7 symbols has at least 5,901 letters. The package is built on Bruno Bucciotti's proof
of 5,899, which in turn includes files of five other authors. The searches and the case division for 5,901 are new.

`LICENSE` is the Apache License 2.0. It covers only the files of Jakub Halfar, as listed below. It does not cover the files of the other
authors, included or adapted. Where there is a licence text, it is in `licenses/`.

## Bruno Bucciotti, Haruhi_problem

https://github.com/Whov/Haruhi_problem, commit 83248bc38f2df2fd605608d0538fdbad46a7dc19, MIT License, `licenses/LICENSE-MIT.txt`: the price certificates and the proof of 5,899.
His project has this one licence text, with the copyright line of Osman Kaan Cesur, for his own files too. Its NOTICE says that the files were written
with substantial help from Claude (Anthropic).

Included unchanged: `PricedCut`, `Rows7`, `Lanes`, `Raw`, `Search`, `Step`, `Whole`, `Checks`, `Facts`, `Tab*`, `Model`, `Walk`, `Rules`, `Parts`,
`Close`, `Cert`, `Gap`, `Sound`, `Fin`, `Dead`.

Modified (the MIT notice applies to these parts). `FastOK`, `Ends` and `Seven` say at their top which files they follow:

| File | Adapted from |
|---|---|
| `Fast.lean` | `Raw.lean`, `Checks.lean`: the same search and the same tests as an ordinary compiled program |
| `FastOK.lean` | `Sound.lean`, `Dead.lean`: `dead_of` and `deadC_ok` with other hypotheses |
| `Ends.lean` | `Sound.lean`, `Close.lean`, `Cert.lean`, `Fin.lean`: the same theorems for a chain that ends at a beginning |
| `Seven.lean` | `Close.lean`, `Fin.lean`: the cut of a chain at its last minimum |
| `Last.lean` | `Last.lean`: the last step `almanac_lower`; the rest is new |
| `AlmanacSolution.lean` | `AlmanacSolution.lean`: another number and another theorem name |

## Jakub Halfar

New files of this package, Apache License 2.0, `LICENSE`: `Search7`, `FastB`, `Lists`, the certificates `Ck*`, and what is new in the modified files above.
I developed them with Claude.

https://github.com/jhalfar/superpermutations, Apache License 2.0, `licenses/halfar-LICENSE.txt` and `licenses/halfar-NOTICE.txt`: the modules in
`LowerBounds/` and `Superperm/`, among them Theorem N, as included in Bruno Bucciotti's project (without `#print` lines).

## Julien Launay, superpermutation-seven

https://github.com/slippylolo/superpermutation-seven: his Lean proof of 5,902, published on 31 December 2026, gave me the idea to prove 5,901 again with price
certificates. No code is taken from his repository.

## Copies of the other libraries

The modules in `LowerBounds/`, `Superperm/`, `Hunter/` and `PreimageChain/` are the copies in commit 83248bc of Bruno Bucciotti's project, which has them
from Osman Kaan Cesur's superpermutation-46135. Fifteen of them were modified there, and each says so in its first line: `Hunter/Bounds`,
`Hunter/Pointwise`, `Hunter/ProofsExitless`, `Hunter/ProofsGreedy`, `Hunter/ProofsGreedy2`, `Hunter/ProofsLedger2`, `Hunter/ProofsPu`, `Hunter/Words`,
`PreimageChain/ChainGraph`, `PreimageChain/ComponentGeometry`, `PreimageChain/Numerics`, `PreimageChain/Parameters`,
`PreimageChain/PortalCoordinates`, `LowerBounds/NCore` and `LowerBounds/SBridgeChain`. The changes are imports, proofs adapted to Lean 4.35, and the
finite enumeration in `PortalCoordinates`.

## Osman Kaan Cesur, superpermutation-46135

https://github.com/osmankaancesur/superpermutation-46135 (Almanac b/74), MIT License, `licenses/LICENSE-MIT.txt`: `Accounting.lean` and
`Chains.lean`, and parts of the arguments in `Rows7`, `Close` and `Sound`.

## Zach Hunter and Uku Raudvere, superpermutations-hunter

https://github.com/urdvr/superpermutations-hunter, Apache License 2.0, `licenses/hunter-LICENSE.txt`: the modules in `Hunter/`.

## Xiaolong Liu, superpermutations-preimage-chain-lower-bounds

https://github.com/Haruhiyuki/superpermutations-preimage-chain-lower-bounds, Creative Commons Attribution 4.0 International,
`licenses/preimage-LICENSE.txt`: the modules in `PreimageChain/`.

## Jay Pantone, superperm-upper-43-80

https://github.com/jaypantone/superperm-upper-43-80, Apache License 2.0, `licenses/pantone-LICENSE.txt`: `Challenge.lean`.

## Superpermutation Almanac

`AlmanacDefs.lean`, `AlmanacStatement.lean` and `AlmanacChallenge.lean` are the files of the Almanac (superpermutations.com).

No author of these sources is represented as endorsing this result.
