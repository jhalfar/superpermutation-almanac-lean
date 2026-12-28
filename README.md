# Every superpermutation on 7 symbols has at least 5,901 letters

This repository is one Lean submission to the [Superpermutation Almanac](https://superpermutations.com). A
superpermutation on 7 symbols is a word that contains each of the 5,040 permutations of the symbols as a contiguous
block.

| statement | file | meaning |
|---|---|---|
| `Almanac.LowerBoundAt 7 5901` | [`AlmanacSolution.lean`](AlmanacSolution.lean), theorem `lower_seven` | every superpermutation on 7 symbols has length at least 5,901 |

I submitted a Lean proof of [5,900](https://superpermutations.com/b/63) to the Almanac on 19 November 2026. On 27 November Stefan Djokovic published a Lean
proof of 5,900 that uses my formalization of the reduction and evaluates the searches much faster. Most searches for
several pieces at once in this repository, and the proof that they are complete, are based on his work (see
[Credits](#credits)).

The finite searches are evaluated with `native_decide`, so the theorem trusts the Lean compiler as well as the kernel.

## Main idea of the proof

A word that contains all permutations gives a Hamiltonian path in the graph whose vertices are the permutations and
whose edges carry the number of letters to add. A theorem about standard configurations (`LowerBounds/N*.lean`) turns
such a path into a system of rows. A row is a chain of at most six rotation classes: edges of weight 1 run through a
class, and an edge of weight 2 leads to the next one. A row with fewer than six classes has holes, one for each class that
is missing. The links between rows have weight 3 or more. The theorem gives a cost to each configuration and says: if no
valid configuration on 7 symbols has cost at most 136, then every superpermutation has at least 5,901 letters.

So suppose that a configuration of cost at most 136 exists.

1. I cut it at its expensive links into pieces. A piece is a sequence of rows joined by links of weight 3 and 4, or a
   ring, which closes up. A piece with $`r`$ rows, $`h`$ holes and $`t`$ links of weight 4 has value $`r-h-5t`$ and
   weight $`h+6t`$. The accounting (`LowerBounds/A16*.lean`) shows that the pieces have total value at least 40 and
   total weight at most 96.
2. The pieces use different rotation classes, except for a small number that they can share. This limits their total
   value, and a finite search can find the limit. The statements K0 to K10 bound one sequence: with exactly
   $`s`$ links of weight 4 and $`x`$ holes, where $`x \le 96-6s`$, it has at most $`D_s(x)`$ rows. The numbers
   $`D_s(x)`$ are a table in `LowerBounds/K16Tables.lean`. One sequence alone then has value at most 39.
3. The joint statements T1 to T9 bound the total value of two to five pieces, for each combination of sequences and
   rings that the table alone does not exclude. With them every case of step 1 is impossible.

Each of these statements is proved by a search. It takes a counterexample with the fewest rows and builds it row by
row. By symmetry the first row starts with the permutation `1234567`. The search can stop early at many places, because
all parts of a shortest counterexample obey the bounds that are already known, and because the counterexample can be
read backwards or have its equal pieces exchanged. For every rule there is a proof that it keeps a counterexample if
there is one. A search that ends without a find therefore proves its statement.

The two layers that take most of the time work as follows.

* For one sequence, the arithmetic of the bounds does not depend on the words. `Seven/Diagram.lean` compiles it into a
  finite diagram of states before the search. A program builds the diagram, and a separate check in Lean, proved
  correct, accepts it only if its tests are safe. The search then walks through the words and the diagram together
  (`Fast7/Bulk.lean`). Most parts of K0 to K4 run a faster version of this search, which reads the moves and the diagram
  from byte tables (`Fast7/Swift.lean`). It first compares every table entry with the record it stands for, and runs the
  search of `Fast7/Bulk.lean` if one of them differs. `Fast7/SwiftEq.lean` proves that both versions give the same result
  for all arguments.
* For several pieces, T1 to T5 use Stefan Djokovic's `FastJ16Search` with further rules: tables of lower bounds on the
  price of the next row, a splice rule for a row that continues an earlier one, and a filter that uses the holes of the
  previous row. T6 to T9 use my own search, `LowerBounds/J16Search.lean`.

Most searches are cut into parts by the state they have reached at a fixed depth. One file evaluates one part or several
parts, and some searches have only one file. No search uses the result of another one, so Lake can build these files side by
side. Only `DualAudit.lean` waits for `Seven/SeedAtom.lean`, because it uses definitions from that file. The assembly proves
that the parts cover all cases.

## Map of the modules

[`SevenLower27.lean`](SevenLower27.lean) proves the final theorem, [`AlmanacSolution.lean`](AlmanacSolution.lean) states
it for the Almanac, and [`Checkpoint.lean`](Checkpoint.lean) prints its statement and its axioms.

| modules | contents |
|---|---|
| `Hunter/`, `PreimageChain/`, `Superperm/`, `Challenge.lean` | words, the graph of permutations, the links between the definitions of the authors |
| `N*`, `S*` in `LowerBounds/` | standard configurations and the theorem about their cost |
| `D*`, `P*`, `K*`, `A15*`, `J15*` in `LowerBounds/` | parts of my proofs of 5,899 and 5,900 that are used again: tables, rules, engines and their completeness |
| `ChainCapacity*`, `ComponentCapacity*`, `JCoverage`, `JEntryTree`, `JLinks`, `LemmaZ*`, `TheoremA`, `TheoremBCore` in `LowerBounds/` | capacity of chains and components, the links between components, and general lower bounds, from my earlier proofs |
| `A16*`, `K16*`, `J16*`, `F5901.lean` in `LowerBounds/` | the accounting for 5,901, the statements K and T, and the bound from these statements |
| `Fast*`, `Merit*`, `Rim*`, `Scalar*`, `Seed*` in `LowerBounds/` | the joint search of Stefan Djokovic and variants of it, with proofs |
| `Seven/`, `FiveJ/` | the diagram for one sequence, the rules for several pieces, the T searches and their assembly |
| `Fast7/`, `Pivot*`, `Braid*`, `Flash*`, `Bulk*`, `Batch*`, `Toll*`, `Twin*` | the fast search for one sequence and its completeness, the searches for K0 to K4 |
| `Prior*`, `Hinge*`, `CheckD*`, `Upper7Peak.lean`, `Upper8Peak.lean` | K5 to K8 |
| `Dual*`, `Fare*`, `RimGate.lean`, `NineGate.lean`, `Reduced.lean`, `Window.lean`, `Order.lean`, `Short.lean`, `Exclude.lean`, `Guarded.lean` | the statement T3 for two rings and a sequence |
| the other files at the top level | small steps of the completeness proofs |

These files hold the finite searches:

| statement | about | files | number of files |
|---|---|---|---:|
| K0 to K4 | a sequence with 0 to 4 links of weight 4 | `Fast7/BK*.lean`, `CheckK*.lean` | 1,965 |
| start of K0 to K4 | short sequences | `Seven/Initial*.lean` | 5 |
| K5 to K10 | a sequence with 5 to 10 links of weight 4 | `CheckD*.lean`, `Seven/D9.lean`, `Seven/D10.lean` | 13 |
| T1 | two sequences | `Seven/` with `ClaspBand`, `ClaspFullBand`, `RidgeBand`, `WholeBand` | 217 |
| T2 | a ring and a sequence, ten ranges of holes and values of the ring | `Seven/` with `Tree*Band`, `CyclicUpperBand`, `CyclicUpperCBand`, `CrownLowerBand`, `CrownLowerCBand`, `Js*` (without `JsFourth*`), `RimE*`, `RimG*`, `J1*`, `J2*`, `J3*` | 358 |
| T3 | two rings and a sequence | `Seven/` with `FareBand`, `RimBand`, `FareGate*`, `NineResult` | 24 |
| T4 | a ring and two sequences | `Seven/JsFourth*.lean` | 6 |
| T5 | three sequences | `Seven/Profit*.lean` | 6 |
| T6 | three rings and a sequence | `Seven/Six*.lean` | 21 |
| T7 | two rings and two sequences | `Seven/Middle*.lean` | 9 |
| T8, T9 | one ring with three sequences, four rings with one | `Seven/LastEight.lean`, `Seven/LastNine.lean` | 2 |
| tables and short lists | rings with at most 63 holes, five profiles of the 5,899 proof, two small lists | `Seven/Ring63*.lean`, `Seven/Bands0t127.lean`, `LowerBounds/PProfNative.lean`, `DualAudit.lean`, `Seven/SeedAtom.lean` | 8 |

## Build and check

Lean `leanprover/lean4:v4.35.0`, Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`:

```
python3 checks/check_precompiled.py
lake exe cache get
lake build Checkpoint AlmanacSolution
```

The first command needs Python 3.11 or newer. It reads the sources only and fails if a search depends on a definition
that is not compiled to a library, since such a search runs many times slower. Lake runs several files at once, and
`LEAN_NUM_THREADS` limits them.

The build ends with the statement and the axioms:

```
SuperpermLowerBounds.Seven.Prefix.Grid.lower_seven : Almanac.LowerBoundAt 7 5901
```

[`sources.sha256`](sources.sha256) lists the SHA-256 of the files.

## Cost

The build took 727 CPU hours. This is the sum over all modules of the final build, each counted once. I measured it on a
desktop computer with 32 CPU threads that did other work too. Part of the modules was built again after a change of the
sources, so there is no wall time for one complete build.

| files | CPU hours |
|---|---:|
| K0 to K4 | 314.1 |
| T1 | 168.1 |
| T6 | 91.3 |
| T2 | 89.5 |
| the other searches | 63.3 |
| files without a search | 0.9 |

The longest file, `Seven/ClaspBand923_924.lean`, took 18.6 hours. No file used more than 3 GB of memory of its own, and the
running files share the memory of the imported files.

## What is trusted

`lower_seven` depends on `propext`, `Classical.choice` and `Quot.sound`, and on one axiom for each search that
`native_decide` evaluated, 2,638 in all. The name of such an axiom ends in `._native.native_decide.ax_1_1` or a similar
number. It says that the compiled program returned the value in the theorem. So for these values the proof trusts the Lean
compiler and runtime. The searches run from a shared library that Lake builds from the definitions in this package, so the
proof also trusts the C compiler and the linker of the Lean toolchain, and Lake for building and loading that library. The
kernel checks everything else. There is no other axiom. The only `sorry` is in `AlmanacChallenge.lean`, the file of the
Almanac that states what is to be proved. The proof does not import it.

The programs that built the tables and chose the parts are not trusted. Lean checks each table where it is used, and the
cover of the parts is a theorem.

## Credits

The joint search for T1 to T5 is based on the faster search in Stefan Djokovic's Lean proof of 5,900
([superpermutation-almanac-lean](https://github.com/StefanDjokovic/superpermutation-almanac-lean), commit `d8beb42a`).
Five of his files are included unchanged, and 59 are adapted from them. All evaluations for T1 to T5, 611 of the 643 for
T1 to T9, use these files. [`NOTICE.md`](NOTICE.md) lists them.

The reduction from words to paths uses the
[Hunter-Raudvere library](https://github.com/urdvr/superpermutations-hunter) and Xiaolong Liu's
[preimage-chain library](https://github.com/Haruhiyuki/superpermutations-preimage-chain-lower-bounds).
`Challenge.lean` is from Jay Pantone's [superperm-upper-43-80](https://github.com/jaypantone/superperm-upper-43-80), and
`AlmanacDefs.lean` is the definitions file of the Almanac. The earlier parts of my proof, with a written version of the
argument, are in [jhalfar/superpermutations](https://github.com/jhalfar/superpermutations). I developed this proof with
OpenAI Codex and Claude.

My own files are under the Apache License 2.0, whose text is in [`LICENSE`](LICENSE). It does not cover the files of the
other authors. [`NOTICE.md`](NOTICE.md) gives their sources and the changes, and where there is a licence text, it is in
[`licenses/`](licenses).
