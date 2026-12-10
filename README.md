# Superpermutation bounds in Lean: S(11) ≥ 43,917,906

Every result with its Almanac page, tag and commit is listed in [RESULTS.md](RESULTS.md). Each batch is one commit
that replaces the files of the one before.

A batch submission to the [Superpermutation Almanac](https://superpermutations.com). The full development, with
the words and the other proofs, is in [jhalfar/superpermutations](https://github.com/jhalfar/superpermutations).

## What it proves

[`AlmanacSolution.lean`](AlmanacSolution.lean) states one result:

| statement | meaning |
|---|---|
| `Almanac.LowerBoundAt 11 43917906` | every superpermutation on 11 symbols has length at least 43,917,906 |

This is one more than the bound listed so far, Stefan Djokovic's 43,917,905 (Almanac
[b/60](https://superpermutations.com/b/60), received 26 November 2026). He proved it with Theorem C of my earlier
lower-bound files and a tropical dual certificate that the kernel checks, at the slope c = 36/389 ≈ 0.092545. This
batch uses the same Theorem C at the larger slope c = 1305/13982 ≈ 0.0933343. I did not find a tropical certificate
at that slope (my own certificate generator did not finish at 0.0928 and above), so the window inequality is checked
by the plain window search. That search needs native code, so the proof uses `native_decide`, earns half the points
and is reviewed by hand, as the site's rules describe. There is no kernel-only proof of this bound.

The idea of a compiled copy of the search with a proved link to the kernel definition comes from William Echols's
and Stefan Djokovic's earlier batches. William Echols's [b/45](https://superpermutations.com/b/45) used Theorem C
with a re-tuned slope before.

### The certificate

Theorem C (from [`proofs/lean/lower`](https://github.com/jhalfar/superpermutations/tree/64ab6a7/proofs/lean/lower)
of the main repository) gives a lower bound `boundC k cn bn q` once the model
statement `ModelStatement k cn bn q` holds, which says that every window of a chain satisfies the inequality with
$`c = c_n/q`$ and $`b = b_n/q`$. This batch uses

| symbols | `ModelStatement k cn bn q` | c | states of the search | deepest window (pieces) | bound |
|---|---|---|---|---|---|
| 11 | `11 1305 73848 13982` | 1305/13982 = 0.0933342... | 2,280,345,812 | 8,460 | 43,917,906 |

The model statement comes from `S.wstatement_of_search`, given the run check `S.runSearch_11` (kernel) and
`S.search 11 110551 27964 195748 223712 73848 10000 = false`. That search has 2.28 billion states, far beyond what
the kernel can evaluate.

### How the search is checked

* [`LB11/Engine.lean`](LB11/Engine.lean) is a compiled copy of the search for 11 symbols, written for speed. Its
  codes are `UInt64`, and the set of used classes is one hash table (`Array Nat`, linear probing) updated in place
  and restored on the way back. The engine returns the table it was given when it finds nothing, and the empty
  array otherwise: a violating window, no fuel left, or no free slot. The file imports nothing, and Lake compiles
  it to a shared library (library `LB11Engine`, `precompileModules = true`), so `native_decide` runs compiled code.
* `LB11/Part00.lean` … `LB11/Part15.lean`: `partOk … 16 j = true` by `native_decide`, one file per part. The engine
  is cut at fuel 8500 (1,500 pieces deep). Part `j` keeps the states at the cut whose number `shardOf y P % 16` is
  `j`, so the 16 parts together cover the whole search. Each part also repeats the 0.8 million states above the cut.
* [`LB11/Arith.lean`](LB11/Arith.lean), [`LB11/Table.lean`](LB11/Table.lean), [`LB11/Sound.lean`](LB11/Sound.lean),
  [`LB11/Final.lean`](LB11/Final.lean) are checked by the kernel, with the axioms `propext`, `Classical.choice` and
  `Quot.sound` only:
  * the `UInt64` arithmetic of the engine equals the arithmetic of `SSearch.lean`;
  * the table holds exactly the classes of the search's tree;
  * a non-empty result means that the search of `SSearch.lean` (`goK`) finds nothing below the state, for the cut
    search with the leaf of its part;
  * `E11.search_false_of_parts`: if all parts return `true`, then `S.search 11 … = false`.
* [`LB11/Cert.lean`](LB11/Cert.lean) assembles the window statement, the model statement, `ConditionsC`,
  `boundC 11 1305 73848 13982 = 43917906` and the bound for `SuperpermutationBounds.Covers`.
  [`LowerLinks.lean`](LowerLinks.lean) turns that bound into the Almanac template.

So beyond the kernel the proof trusts the 16 evaluations of `LB11/Engine.lean` (146 lines) through
`Lean.ofReduceBool`: the Lean compiler, its runtime and the C compiler that builds the shared library.

## Build

Lean `leanprover/lean4:v4.35.0`, Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`:

```
lake exe cache get
lake build AlmanacSolution
printf 'import AlmanacSolution\n#print axioms AlmanacSubmission.lower_eleven\n' > Axioms.lean
lake env lean Axioms.lean
```

The axioms are `propext`, `Classical.choice`, `Quot.sound` and the 16 `native_decide` certificates
`SuperpermLowerBounds.E11.part_NN._native.native_decide.ax_1_1`.

On my machine (Linux under WSL 2, Mathlib from its cache) I measured:

| step | time | memory |
|---|---|---|
| `lake build AlmanacSolution` from an empty build directory, 8 CPUs, at most 8 Lean processes | 827 s wall, 1,869 s of CPU | at most 9.5 GB proportional set size, summed over all processes |
| the 16 `native_decide` parts again, one after the other on 1 CPU | 852 s wall (807 s in the parts, 25 to 104 s each) | 1.0 GB |
| `lake env leanchecker --fresh AlmanacSolution`, 1 CPU | 1,526 s | 8.5 GB |
| `lake env leanexport AlmanacSolution -- AlmanacSubmission.lower_eleven` | 40 s, 97 MB | 6.4 GB |
| NanoDa on that export, 1 CPU, the three axioms and the 16 part axioms permitted | 18 s, "Checked 13246 declarations with no errors" | 0.1 GB |

## Sources and licences

The project includes Lean files from [jhalfar/superpermutations](https://github.com/jhalfar/superpermutations)
(commit `64ab6a7`), from the Hunter-Raudvere library
[superpermutations-hunter](https://github.com/urdvr/superpermutations-hunter) (commit `d452221`) and from Jay
Pantone's [superperm-upper-43-80](https://github.com/jaypantone/superperm-upper-43-80) (commit `c8fb7ff`), all
under the Apache License 2.0. It also includes files from Xiaolong Liu's
[superpermutations-preimage-chain-lower-bounds](https://github.com/Haruhiyuki/superpermutations-preimage-chain-lower-bounds)
(commit `8474c74`), under CC BY 4.0. The licence texts are in [`licenses/`](licenses/). Each changed file says at
its top what changed. The fixes for Lean 4.35.0 follow the compatibility changes in Pantone's release "A
polynomial error estimate for superpermutation length". [`NOTICE`](NOTICE) has the details, and
[`SOURCES.tsv`](SOURCES.tsv) gives the SHA-256 of the original of every copied file. `AlmanacDefs.lean`,
`AlmanacStatement.lean` and `AlmanacChallenge.lean` are the Almanac's files, unchanged. The files in `LB11/` are
new.
