# A lower bound for superpermutations on 7 symbols, checked by the Lean kernel

[`AlmanacSolution.lean`](AlmanacSolution.lean) states one result:

| statement | meaning |
|---|---|
| `Almanac.LowerBoundAt 7 5899` | every superpermutation on 7 symbols has length at least 5,899 |

No module uses `native_decide`: the kernel evaluates every finite search. The last command under [Build](#build) prints the
axioms of `AlmanacSubmission.lower_seven`. They have to be `propext`, `Classical.choice` and `Quot.sound`, and nothing else.

The mathematics is that of my earlier proof of the same bound in
[jhalfar/superpermutations](https://github.com/jhalfar/superpermutations): the model of standard configurations, the
accounting at cost 134, and twelve finite searches (F0 to F5 for sequences of rows with 0 to 5 links of weight 4, FR for
rings, FF0 to FF4 for profiles). My first kernel version is the ninth batch in
[superpermutation-almanac-lean](https://github.com/jhalfar/superpermutation-almanac-lean) (commit `0734844`). Nearly all of its
kernel time goes to F0, F1, F2, F3 and FR. In this version these five searches are written in another way, and the whole build took 111
CPU-hours (see [Cost](#cost)). The other seven searches are unchanged.

## Terms

| term | meaning | defined in |
|---|---|---|
| block | the 7 rotations of a permutation of the 7 symbols; there are 720 blocks | |
| link of weight `w` | the step from the last word of one block to the first word of the next, which overlap in `7 - w` symbols | `PSeq.lean` |
| row, hole | a row is 1 to 6 blocks joined by links of weight 2; each block missing to 6 is a hole | `TRow` in `PSound.lean`, `holesT` in `PLevels.lean` |
| sequence | rows joined by links of weight 3 or 4, with no block used twice | `IsSeq` in `PSeq.lean` |
| standard configuration | the form into which the proof brings a superpermutation: a kernel and the components that hang on it, all of them made of rows | `NConfig` in `NConfig.lean` |
| accounting at cost 134 | the counting argument that no such configuration costs 134 or less, from the results of the twelve searches | `no_config_134` in `PTheorem.lean` |
| cap | an upper limit for the number of rows of a sequence with a given number of holes; F0 to F5 prove the caps | `SeqCapLt` in `PLevels.lean`, numbers in `PTables.lean` |
| ring | a sequence whose end is joined to its start by a link of weight 3; FR proves its caps | `Closes` in `PSeq.lean`, `RingCapT` in `PLevels.lean` |
| profile | a list of chains (sequences without links of weight 4), each with at least so many rows and at most so many holes; FF0 to FF4 prove that five profiles do not exist | `NoProfile` in `PModel.lean` |
| potential | a linear function of the numbers of rows, holes and links; a search keeps its least and its largest value so far, and leaves out a sequence when it is enough to search its reversal | `potN`, `potS` in `KSearch.lean`, proof in `KPot.lean` |
| mask | six bits: which lengths of the next row are worth a visit | `KSearch.lean` |

The files in the last column are in `LowerBounds/`.

## The idea

A search goes along a sequence of rows. At every step it knows the last word, the blocks used so far (the marks,
a number `B` with 720 bits) and a label: the number of links of weight 4, the number of rows, the number of
holes, and the two potentials. In the first version the kernel did arithmetic on the label at every step and read the
rows that can follow a word (its word record) from a tree.

* **Every label is a constant.** The rule of a search looks only at the label, never at the marks. So I compute the graph of
  labels in advance. Each label becomes a definition that calls the definitions of its at most twelve successors. The kernel
  only unfolds definitions, and never compares or subtracts at a label.
* **Every table entry already contains its successors.** For a word, the entry lists the rows that can follow, with the
  marks and the last words written out as numbers. A row with a used block is skipped by one test of `B`.
* **Labels with the same definition share it.** F0 has 151,691 labels but 18,592 definitions, because the potentials are
  rounded to multiples of 10. Rounding makes the search a little longer and never loses a sequence: the rule allows more when
  the potentials are rounded outwards (`CutMono` in `Auto/Sound.lean`, proved by `cutR_mono` in `Auto/Rule.lean`).

The definition of a label is a function `Nat → Nat → Bool` of the last word and the marks. The Lean files call it a *state*. It
answers `true` if the search below it ends without a sequence that breaks the cap.

## Map of the modules

| directory | content |
|---|---|
| `Auto/` | the method: `Core` (the definitions that the kernel evaluates), `Sound` (one step is sound, and the whole search gives `KStmt16`, the statement of the written proof about F0 to F5, in `LowerBounds/K16Sound.lean`), `Step` (links of weight 4), `Rule` (from the search to the cap `PS.SeqCapLt`), `Ring` and `RingRule` (the same for the rings of FR), `Tab` (the command that writes a table and proves what it lists), `Mac` and `Tac` (short notation and three tactics for the generated files) |
| `Search/Tabs/` | one line per table: `auto_table light 63` computes the table for the mask 63 from the word records (`wrecT`, in `Cert/W.lean`) and proves its specification |
| `Search/F0/` .. `Search/F3/`, `Search/FR/` | the five searches, generated: `Rec`, `RecC` (the rule records, which give for each label what the search does next, and their check against the rule; format in `Cert/RDefs.lean`), `Def` (what soundness of a label means), `St` (the definitions of the labels), `Lab*` (each label is sound), `Task*` (the evaluated lemmas), `Node*` and `Top` (they are put together), `Final` (the cap) |
| `Cert/` | the searches F4, F5 and FF0 to FF4, the word records with their check, and the assembly `Final5899` |
| `LowerBounds/`, `Superperm/`, `Hunter/`, `PreimageChain/`, `Challenge.lean` | the written part of the proof and the libraries it uses |
| `LowerLinks.lean`, `AlmanacSolution.lean` | from the theorem of `Cert/Final5899.lean` to the statement of the Almanac |
| `checks/check_precompiled.py` | a check of the text: it fails if a Lean file uses `native_decide` or `reduceBool`. The proof does not need it |

One search in short, with the names of F1:

1. `Search/F1/St1.lean` has lines such as `noncomputable def a2928 : N := S2! T63 a2826 … H48 dead …`: the definition of a label, with its tables and its
   successors.
2. `Search/F1/Lab*.lean` has one lemma per label, `S t r d m M a`: no sequence with `t` links of weight 4, `r` rows, `d`
   holes and potentials `m`, `M` can be missed by the definition `a`. The tactic `lab` builds the proof from the lemmas of
   the successors.
3. `Search/F1/Task*.lean` has the evaluated lemmas, `Yes! a q B`: the definition `a` answers `true` at the word `q` and the marks
   `B`. This is where the time goes.
4. `Search/F1/Node*.lean` puts these lemmas together up to the first row, and `Final.lean` states the cap.

## What is trusted

* The Lean kernel, its three standard axioms, and the statement in `AlmanacDefs.lean`.
* Nothing about the generated files. A program outside this repository wrote the labels and chose where a search is cut into evaluated lemmas (the words and marks named in `Task*`). If a
  successor, a mask, a potential or a set of marks were wrong, the kernel would refuse the lemma, because every lemma is
  checked against the definitions in `St*.lean`, and the tables and rule records are proved equal to the definitions of the written proof.
* The tactics and the commands in `Auto/Tac.lean` and `Auto/Tab.lean` only write proof terms. The kernel checks what they write.

What to read for a review: the statements of `Auto/Sound.lean`, `Auto/Rule.lean` and `Auto/Ring.lean`, one of the
directories in `Search/`, and `Cert/Final5899.lean`.

## Cost

Measured on one complete build from an empty folder (Lean 4.35.0): 111.2 CPU-hours for all 1,188 modules. It took 6.6 hours of wall
time on a desktop computer with 32 CPU threads that did other work too. 20 modules ran at once for the first two hours, then 16.

| search | visited prefixes | files `Task*` | µs per visit | CPU-hours |
|---|---|---|---|---|
| F0 | 1,874,560,806 | 189 | 98 | 50.9 |
| F1 | 1,177,673,606 | 119 | 99 | 32.3 |
| F2 | 201,052,839 | 21 | 100 | 5.6 |
| F3 | 124,680,967 | 13 | 101 | 3.5 |
| FR | 460,258,289 | 47 | 107 | 13.7 |
| everything else | | | | 5.3 |

The program that writes the files counts the visited prefixes. The other numbers are from the build.

A `Task*` file took between 3 and 21 minutes, and the longest module (`Cert.F4.M0`) 34 minutes. All running modules together used at most 39.7 GB of
memory. `Cert.F4.M0` alone used 11.4 GB, `Cert.F4.M1` 6.8 GB and `Cert.F5.M0` 5.7 GB. Every other module stayed below 3.2 GB, not counting the imported
files, which the processes share.

## Build

Lean `leanprover/lean4:v4.35.0`, Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`.

```
lake exe cache get
LEAN_NUM_THREADS=8 lake build AlmanacSolution
printf 'import AlmanacSolution\n#print axioms AlmanacSubmission.lower_seven\n' | lake env lean --stdin
```

`LEAN_NUM_THREADS` is the number of modules at the same time. A module can use more than one CPU thread, so the load can be higher. With 8 modules at once the
111 CPU-hours are about 14 hours. A build that is stopped goes on with the same command: Lake keeps the finished modules.

## Sources and licences

My own files are under the Apache License 2.0, whose text is in [`LICENSE`](LICENSE). The files of other authors keep their licences.

The project includes Lean files from [jhalfar/superpermutations](https://github.com/jhalfar/superpermutations)
(commit `64ab6a7`), from Zach Hunter and Uku Raudvere's
[superpermutations-hunter](https://github.com/urdvr/superpermutations-hunter) (commit `d452221`) and from Jay
Pantone's [superperm-upper-43-80](https://github.com/jaypantone/superperm-upper-43-80) (commit `c8fb7ff`), all
under the Apache License 2.0, and from Xiaolong Liu's
[superpermutations-preimage-chain-lower-bounds](https://github.com/Haruhiyuki/superpermutations-preimage-chain-lower-bounds)
(commit `8474c74`), under CC BY 4.0. The licence texts are in [`licenses/`](licenses/). Each changed file says
at its top what changed. The fixes for Lean 4.35.0 follow the compatibility changes in Pantone's release "A
polynomial error estimate for superpermutation length". [`NOTICE`](NOTICE) has the details, and
[`SOURCES.tsv`](SOURCES.tsv) gives the SHA-256 of the original of every copied file. `sources.sha256` lists the SHA-256 of every file here. `AlmanacDefs.lean`,
`AlmanacStatement.lean` and `AlmanacChallenge.lean` are the Almanac's files, unchanged.

I developed this proof with OpenAI Codex and Claude.
