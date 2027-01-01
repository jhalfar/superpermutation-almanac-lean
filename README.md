# Every superpermutation on 7 symbols has at least 5,901 letters

This repository is one Lean submission to the [Superpermutation Almanac](https://superpermutations.com). A superpermutation on 7 symbols is a
word that contains each of the 5,040 permutations of the symbols as a contiguous block.

| statement | file | meaning |
|---|---|---|
| `Almanac.LowerBoundAt 7 5901` | [`AlmanacSolution.lean`](AlmanacSolution.lean), theorem `lower_seven` | every superpermutation on 7 symbols has length at least 5,901 |

I proved this bound before, with a different search
([superpermutation-almanac-lean](https://github.com/jhalfar/superpermutation-almanac-lean), commit e6a2f3aee6820a6cf578461e2e9e57449059c517). The build of
that proof took 727 CPU hours. This package proves the same bound with price certificates. Its searches take about 5 CPU hours, so that it fits the
limits of the Almanac.

The form of the certificates and the base of this package come from Bruno Bucciotti's proof of 5,899
([Haruhi_problem](https://github.com/Whov/Haruhi_problem), commit 83248bc38f2df2fd605608d0538fdbad46a7dc19, called the base below). The modules of the method (`PricedCut` to
`Dead`, see [`NOTICE.md`](NOTICE.md)) are his, unchanged. His project stands in turn on my Theorem N and on the work of Osman Kaan Cesur, Zach Hunter
and Uku Raudvere, Xiaolong Liu and Jay Pantone.

Julien Launay's Lean proof of 5,902, published on 31 December 2026
([superpermutation-seven](https://github.com/slippylolo/superpermutation-seven)), gave me the idea to prove my bound again with price certificates.
No code is taken from his repository. `NOTICE.md` lists the sources of all files.

The division into cases, the certificates for chains that end early, a counting argument for disjoint chains, a compiled
checker and the certificates are new. The searches are evaluated with `native_decide`, so the theorem trusts the Lean compiler as well as the kernel.

## Main idea of the proof

A *block* is a rotation class of permutations, 720 in all. A *row* is a run of up to 6 blocks joined by overlaps of 5 letters. A *chain* is a
sequence of rows joined by overlaps of 4 letters. A word of at most 5,900 letters gives q ≥ 1 disjoint chains that use every block exactly
once (`Rows7`, from the base). Together they have at most 137 - q rows. Count 50 for each row and take off b for each block that a row misses,
with a number b that may depend on q. Then the sums of the q chains add up to at least

720b - (6b - 50)(137 - q).

Let T be this number divided by q, rounded up. The best of the q chains has a sum of at least T. I cut this chain where its partial sums are lowest for
the last time. The part after the cut starts with a full row, and its sum is at least T too. A *beginning* is a beginning of this part.

A certificate is a beginning with a price for every block. It proves that no such family has a chain that starts like that after the cut. In the files
it is the path of the beginning, the numbers kap, G, L and z of the base, and the prices as text.

| chains | b | T of the tree | T of each q | certificates | for ends | files |
|---|---:|---:|---|---:|---:|---|
| q = 1 | 66 | 464 | 464 | 12,198 | 4 | `CkA*` |
| q = 2 | 66 | 405 | 405 | 16,369 | 30 | `CkB*` |
| q = 3, q = 4, q = 6 | 57 | 293 | 638, 551, 465 | 182,628 | 72 | `CkC*` |
| q = 5 | 50 | 600 | 600 | 89,378 | 2 | `CkG*` |
| q = 7 | 51 | 476 | 476 | 8,474 | 0 | `CkE*` |
| q = 8 | 56 | 429 | 429 | 1,469 | 0 | `CkH*` |
| q = 9, q ≥ 10 | 70 | 274 | 338, 341 | 3,140 | 72 | `CkD*` |

The files also hold the beginnings that die out without prices.

Each line of the table is one tree of beginnings. T of the tree is the value that the tree uses for all its q, and the next column has the T of each q,
which the ends use (step 2).

1. (`Lists`) For each line of the table a check shows that the beginnings in the certificates are complete: every chain that reaches T starts
   with one of them after the cut.
2. (`Ends`) A beginning whose sum has already reached T may also be the whole chain from there on. Those cases have their own certificates, for
   each group of q separately, because T depends on q. The trees use different b because some of these beginnings have no certificate for some q.
   Another b puts their sum below T.
3. (`Seven`) For five chains one such case is left without a certificate, and for seven chains four. With five chains b = 50, T = 600 and the sums
   add up to at least 3,000 (5 · 599 = 2,995). With seven chains b = 51 and the sums add up to at least 3,440, so the best chain has 492 or more. The tree uses the
   smaller T = 476, and seven chains below 476 cannot reach 3,440 (7 · 475 = 3,325). A chain that reaches T ends along one of these paths,
   up to the names of the letters, and its sum is at most the sum along this path. The paths of different chains use different blocks. A search
   over all images of the paths (`few` in `Search7`) shows that no set of pairwise disjoint images has sums that are large enough, even when every
   other chain has the sum T - 1.
4. (`Last`) The cases together give the bound.

`Fast.lean` is the checker, an ordinary Lean program of 265 lines. Prices, beginnings and sums of the certificates are data in the files
`Ck*`. `FastOK` and `FastB` prove that its answer `true` implies the statement about chains that the base proves with its own kernel search.

## Map of the modules

[`Last.lean`](Last.lean) proves the final theorem and [`AlmanacSolution.lean`](AlmanacSolution.lean) states it for the Almanac.

| modules | contents |
|---|---|
| `LowerBounds/`, `Superperm/`, `Hunter/`, `PreimageChain/`, `Accounting`, `Chains`, `Challenge` | words, the graph of permutations, Theorem N, the definitions of the authors |
| `PricedCut`, `Rows7`, `Lanes`, `Model`, `Walk`, `Rules`, `Parts`, `Close`, `Gap`, `Sound`, `Fin`, `Dead`, `Cert` | the base: blocks, rows, chains and price certificates |
| `Raw`, `Search`, `Step`, `Whole`, `Checks` | the search of the base on plain numbers, and its proof |
| `Tab*`, `Facts` | tables of the 5,040 permutations, checked against their definition |
| `Fast`, `FastOK`, `FastB` | the compiled checker and its proof |
| `Ends`, `Search7`, `Seven` | chains that end at a beginning, and the disjoint images |
| `Ck*` | the certificates, 488 files |
| `Lists`, `Last` | the cover of all beginnings, and the bound |

## Build and check

Lean `leanprover/lean4:v4.35.0`, Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`:

```
lake exe cache get
lake build AlmanacSolution
```

## Cost

About 95 billion states are visited, at about 0.18 µs each. The files of this repository have 351 MiB together, the largest has 3.0 MiB.
The export of the theorem has 709 MiB. NanoDa checks it in 1 minute with 1.1 GB of memory, and `leanchecker --fresh` checks the theorem in 4 minutes
with 4.3 GB. Both take the values from `native_decide` as axioms.

## What is trusted

`lower_seven` depends on `propext`, `Classical.choice` and `Quot.sound`, and on one axiom for each check that `native_decide` evaluated,
500 in all. The name of such an axiom ends in `._native.native_decide.ax_1_1`. It says that the compiled program returned the value in
the theorem. So for these values the proof trusts the Lean compiler and runtime. The checker runs from a shared library that Lake builds from
`Fast`, `Search7`, `Raw` and the tables (`precompileModules`), so the proof also trusts the C compiler and the linker of the Lean toolchain, and
Lake for building and loading that library. The kernel checks everything else. No proof uses `sorry`, and
the project adds no axiom of its own.

The 500 checks are of three kinds:

| number | where | statement |
|---:|---|---|
| 488 | one in each `Ck*` | `g.all (goodP 137 b T q more) = true`, for ends `goodEP`: all certificates of the file pass the checker |
| 10 | `Lists` | `coverE b T 200 all end = true`: the beginnings of a tree are complete |
| 2 | `Lists` | `few b T n S family = true`, with 50, 600, 4, 3000 for five chains and 51, 476, 6, 3440 for seven: the search of step 3 |

No definition that is evaluated has a replacement implementation (`implemented_by`, `csimp`, `extern`). The compiled functions are the ones that the
theorems of `FastOK`, `FastB`, `Ends` and `Seven` speak about. Sets of blocks are numbers of 720 bits, so the proof also trusts the arithmetic of
Lean on large numbers (GMP).

The program that found the prices is not trusted. Lean checks each certificate.

## Licences

I developed this proof with Claude. My own files are under the Apache License 2.0, whose text is in [`LICENSE`](LICENSE). It does not
cover the files of the other authors. [`NOTICE.md`](NOTICE.md) gives their sources and the changes, and the licence texts are in
[`licenses/`](licenses).
