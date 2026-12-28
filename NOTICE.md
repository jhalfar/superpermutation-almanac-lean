# Notice

Sources of the Lean proof that every superpermutation on 7 symbols has at least 5901 letters. The package combines
files of five other authors, files of my own repository and new files.

LICENSE is the Apache License 2.0. It covers only the files of Jakub Halfar: the modules from my repository
jhalfar/superpermutations and the new files, as listed below. It does not cover the files of the other authors, included
or adapted. The sections below give the source of each. Where there is a licence text, it is in licenses/.

## Stefan Djokovic, superpermutation-almanac-lean

https://github.com/StefanDjokovic/superpermutation-almanac-lean, branch n7-5900, commit
d8beb42a47aed0ad5d844fea90c327b85500cafa (27 November 2026): a Lean proof of S(7) >= 5900. It uses the
reduction and its Lean proof from jhalfar/superpermutations, commit 64ab6a7 (see below), with new and faster searches.
The joint search for the statements T1 to T5 and the proof that it is complete are based on this work.
All evaluations for the joint statements T1 to T5 (611 modules) use these files or files adapted from them.

Included unchanged, 5 files:

* LowerBounds/DomTables.lean
* LowerBounds/FastK16Search.lean
* LowerBounds/FastCommonSound.lean
* LowerBounds/FastJ16Search.lean
* LowerBounds/FastJ16Sound.lean

DomTables holds the tables of local replacements, FastK16Search the packed tables for the search of one sequence,
FastJ16Search the joint search, FastCommonSound and FastJ16Sound the proofs about them.

Adapted, 59 files. Each says so at its top. The search files keep the structure of FastJ16Search. They add
restrictions, stored tables and price bounds, and some change the order of the tests. The proof files keep the
completeness proof of FastJ16Sound and add the cases for these changes. Seven/Scalar.lean has a faster version of the
byte reader FastK16.baGetI64 and a proof that both give the same result.

| File | Adapted from |
|---|---|
| DualRide.lean | FastJ16Search.lean |
| DualRideSound.lean | FastJ16Sound.lean |
| FareGo.lean | FastJ16Search.lean |
| LowerBounds/MeritJ16Search.lean | FastJ16Search.lean |
| LowerBounds/MeritJ16Sound.lean | FastJ16Sound.lean |
| LowerBounds/RimJ16Search.lean | FastJ16Search.lean |
| LowerBounds/RimJ16Sound.lean | FastJ16Sound.lean |
| LowerBounds/ScalarJ16Search.lean | FastJ16Search.lean |
| LowerBounds/ScalarJ16Sound.lean | FastJ16Sound.lean |
| LowerBounds/SeedJ16Search.lean | FastJ16Search.lean |
| LowerBounds/SeedJ16Sound.lean | FastJ16Sound.lean |
| Seven/Alpine.lean | FastJ16Search.lean |
| Seven/Bank.lean | FastJ16Search.lean |
| Seven/BoughGo.lean | FastJ16Search.lean |
| Seven/CanopyGo.lean | FastJ16Search.lean |
| Seven/Cedar.lean | FastJ16Search.lean |
| Seven/ClaspBank.lean | FastJ16Search.lean |
| Seven/ClaspCrowd.lean | FastJ16Search.lean |
| Seven/ClaspRake.lean | FastJ16Search.lean |
| Seven/ClaspSilo.lean | FastJ16Search.lean |
| Seven/ClaspTally.lean | FastJ16Search.lean |
| Seven/ClaspWallet.lean | FastJ16Search.lean |
| Seven/ClaspWalletSound.lean | FastJ16Sound.lean |
| Seven/Crown.lean | FastJ16Search.lean |
| Seven/Cyclic.lean | FastJ16Search.lean |
| Seven/Flexible.lean | FastJ16Sound.lean |
| Seven/Hops.lean | FastJ16Search.lean |
| Seven/PriceAGo.lean | FastJ16Search.lean |
| Seven/Prices.lean | FastJ16Search.lean |
| Seven/Rake.lean | FastJ16Search.lean |
| Seven/Ride.lean | FastJ16Search.lean |
| Seven/RidgeBank.lean | FastJ16Search.lean |
| Seven/RidgeCrowd.lean | FastJ16Search.lean |
| Seven/RidgeRake.lean | FastJ16Search.lean |
| Seven/RidgeSilo.lean | FastJ16Search.lean |
| Seven/RidgeTally.lean | FastJ16Search.lean |
| Seven/RidgeWallet.lean | FastJ16Search.lean |
| Seven/RidgeWalletSound.lean | FastJ16Sound.lean |
| Seven/RimFuse.lean | FastJ16Search.lean |
| Seven/RimFuseSound.lean | FastJ16Sound.lean |
| Seven/RimRide.lean | FastJ16Search.lean |
| Seven/RimRideSound.lean | FastJ16Sound.lean |
| Seven/Scalar.lean | FastK16Search.lean |
| Seven/ScalarFuse.lean | FastJ16Search.lean |
| Seven/ScalarFuseSound.lean | FastJ16Sound.lean |
| Seven/ScalarRide.lean | FastJ16Search.lean |
| Seven/ScalarRideSound.lean | FastJ16Sound.lean |
| Seven/SeedFuse.lean | FastJ16Search.lean |
| Seven/SeedFuseSound.lean | FastJ16Sound.lean |
| Seven/SeedRide.lean | FastJ16Search.lean |
| Seven/SeedRideSound.lean | FastJ16Sound.lean |
| Seven/Silo.lean | FastJ16Search.lean |
| Seven/SlopeFuse.lean | FastJ16Search.lean |
| Seven/SlopeFuseSound.lean | FastJ16Sound.lean |
| Seven/SummitGo.lean | FastJ16Search.lean |
| Seven/Tally.lean | FastJ16Search.lean |
| Seven/TrioFlexible.lean | FastJ16Sound.lean |
| Seven/Wallet.lean | FastJ16Search.lean |
| Seven/WalletSound.lean | FastJ16Sound.lean |

Six more of my files share 5 to 11 lines with the files of that commit: PivotFlash.lean, PivotLevels.lean,
Seven/AlpineSound.lean, Seven/CanopySound.lean, Seven/RideKeep.lean and Seven/SummitSound.lean. This counts the lines of at
least 25 characters that are in a Lean file of that commit and in no Lean file of jhalfar/superpermutations at commit
64ab6a7, Hunter/ or PreimageChain/.

## Jakub Halfar, superpermutations

https://github.com/jhalfar/superpermutations, commit 64ab6a783731744882bc1886124faaf370fa9223, Apache License 2.0,
licenses/jhalfar-superpermutations-LICENSE. The other modules of LowerBounds/ and the modules of Superperm/.
A16Core, A16Final, F5901, J16Final and J16Rules were changed for this proof. In the other files A16*, J16* and K16* only
comments differ from the published text.
Seven/Shift.lean adapts a theorem of K16Word.lean from that repository, and Seven/Levels.lean the theorem
K16Pot.seqCap_levelK16.
LowerBounds/SSearch.lean and LowerBounds/PProfNative.lean say at their top that they were changed.
The remaining files of this package are new, by Jakub Halfar, and under the same licence (LICENSE).

## Zach Hunter and Uku Raudvere, superpermutations-hunter

https://github.com/urdvr/superpermutations-hunter, commit d45222190031d162feb1f6f3cf5fe2d11fab726d, Apache License 2.0,
licenses/hunter-superpermutations-hunter-LICENSE. The 75 modules of Hunter/. ProofsGreedy.lean and ProofsGreedy2.lean
were changed for Lean 4.35.0 and say so at their top.

## Xiaolong Liu, superpermutations-preimage-chain-lower-bounds

https://github.com/Haruhiyuki/superpermutations-preimage-chain-lower-bounds, commit
8474c74a15fa59b8ce55bcf6bceaaa23b9a3dca8, Copyright (c) 2026 Xiaolong Liu, Creative Commons Attribution 4.0
International, licenses/liu-superpermutations-preimage-chain-lower-bounds-LICENSE. The 75 modules of PreimageChain/.
ChainGraph.lean, ComponentGeometry.lean and PortalCoordinates.lean were changed for Lean 4.35.0 and say so at their top.

## Jay Pantone, superperm-upper-43-80

https://github.com/jaypantone/superperm-upper-43-80, commit c8fb7ffdd69be1375580710ae11b47a295b1f0f6, Apache License
2.0, licenses/pantone-superperm-upper-43-80-LICENSE. Challenge.lean, unchanged.

The changes for Lean 4.35.0 in the five files of Hunter/ and PreimageChain/ named above follow the compatibility changes
that Jay Pantone recorded for the same files in the release "A polynomial error estimate for superpermutation length"
(verification/compatibility.patch, Apache License 2.0).

## Superpermutation Almanac

AlmanacDefs.lean, AlmanacStatement.lean and AlmanacChallenge.lean are the files of the Almanac (superpermutations.com),
unchanged.
