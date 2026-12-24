# A uniform upper bound for superpermutation length

Write $S(n)$ for the shortest length of a word on $n$ symbols containing every
permutation as a contiguous substring. For every $n\ge 5$ I prove

```math
S(n)\ \le\ n!+(n-1)!+(n-2)!+2(n-4)!+3^{739}(n-5)!.
```

[Jay Pantone's bound 68](https://superpermutations.com/b/68) gives the same
estimate with $`3^{3^{10^{16}+30}}`$ in place of $3^{739}$. The order of the
error stays the same. The new constant has 353 decimal digits. This leaves
open the sign of the error after $2(n-4)!$ and gives no new record words for
small alphabets.

The statement in [AlmanacSolution.lean](AlmanacSolution.lean) asks for a word
of at most the displayed length. The proof of
`AlmanacSubmission.inverse_linear_upper` ends in [Triad/Joint.lean](Triad/Joint.lean).
I used three constructions to cover the full range of $n$.

## Where 739 comes from

For **large alphabets** I use Pantone's reversible sweeps. The part of the
alphabet on which the sweep runs has size $m$, the largest multiple of four
at most $n-19$. I choose the largest integer $T$ satisfying

```math
T^{21}\,3^{197}\le m^2.
```

I need $T\ge 3^{105}$. The exponent 1201 comes from
$21\cdot105+197=2\cdot1201$. Taking $n\ge 3^{1201}+45$ leaves enough
room for the split of the alphabet and guarantees $m\ge 3^{1201}$.
The last step in `tight_design` checks the
cost of assembling the word by integer arithmetic. The bound it checks,
with $`P=262\cdot3^{116}`$ and $`Q=7\cdot3^{700}+4P^6`$, is

```math
2\bigl(38+(300+4\cdot2220)(4+12Q)\bigr)\le 3^{739}.
```

In the **middle range**, from $648^{54}$ up to that threshold, I reuse the
quotient grid from [my bound 67](https://superpermutations.com/b/67).
Here the dimension is at most 45. That lets me use a uniform estimate
in [Sharp/Slim.lean](Sharp/Slim.lean) instead of the logarithmic factors
in the general bound. The extra length is at most

```math
\frac{52\cdot2^{213}}{\sqrt n}\,(n-4)!
\ \le\ 52\cdot2^{213}\sqrt n\,(n-5)!
\ \le\ 3^{138+601}(n-5)!.
```

The last inequality uses $`52\cdot2^{213}\le3^{138}`$ and $n\le3^{1202}$.
This is why it matters how early the sweep can start. Starting it later
would increase the price of covering the middle range.

For **smaller alphabets** I take one representative of each cyclic class
on $n-4$ symbols, write it twice and concatenate the results. Four
applications of the usual recursive construction suffice. The coefficient
I need here is at most $`n^2\le(648^{54})^2\le3^{637}`$.

## What changed in the sweep

### Which positions have to be protected?

A move changes one digit of a ternary tape. The construction has to keep
other changes from interfering with the match. The useful quantity is how
many positions can participate in a move on the *current* tape. It can be
much smaller than the tape length.

I start with [three runs of colours on a circle](Mosaic/Circle.lean).
Moving a boundary changes one colour to the next. I use
[copies of this construction](Mosaic/Supply.lean) to build the
[matching rule](Interlace/Matcher.lean). It has two properties that I
need at the same time.

* For each colour, at most a fraction $200/3^{51}$ of tapes lack a move.
* On each tape a set of at most $2^{75}+9$ positions contains every
  forward and reverse move, across all three colours. A switch preserving
  the checksum leaves that set unchanged.

[ExplicitAccuracy.lean](Triad/ExplicitAccuracy.lean) uses the second
bound to take $`L=54(2^{75}+9)\le3^{51}`$ in the isolation estimate.
The full tape length enters a different estimate.

### Recovering labels from a difference

There are $64\cdot306=19584$ labels in the range I need. They fit in
$`\mathbb{F}_{3^9}`$ with 99 elements to spare. I store
$`(x,x^2+1)`$ in [the header](Triad/Header.lean), using 18 ternary digits.
Given the difference between two such pairs for distinct labels, I can
recover both labels in order. The first coordinate gives $y-x$. Dividing
the second by the first gives $y+x$, and 2 is invertible in this field.
The formal definition gives labels outside the range extra coordinates.

I also changed how the sweep predicts the stopping point after a move.
[Predict.lean](Triad/Predict.lean) uses two possible forecasts and a
parity bit. In [Lanes.lean](Triad/Lanes.lean) I permute the first 112
positions of the register so that the first two levels each fit in 80
ternary digits and the third fits in 104. [FieldRoom.lean](Triad/FieldRoom.lean)
checks that consecutive levels can use the space they share.

### How long should the tracks be?

I give several consecutive tracks the same length before shortening the
next group. For track $i$, starting at zero, put $`W=185\cdot3^{44}`$
and $`H=222\cdot3^{44}`$. The length is

```math
\left\lfloor\frac{m}{L(c_i+1)^2}\right\rfloor,\qquad
c_i=\min\left(H+\left\lfloor i/W\right\rfloor,
\left\lfloor\sqrt{6T/7}\right\rfloor\right).
```

[TrackLengths.lean](Triad/TrackLengths.lean) bounds the total space.
[Moment.lean](Triad/Moment.lean) and [GeometricFee.lean](Triad/GeometricFee.lean)
bound the fourth moment in the cost estimate. This gives the value of
$P$ used above.

## Checking the proof

The project pins Lean 4.35.0 and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679).
From the repository root, with the dependencies installed, run

```sh
lake build AlmanacSolution Triad.LogMatch
lake build
lake env lean Verification.lean
```

[Verification.lean](Verification.lean) prints the axioms of the submitted
theorem and a selection of intermediate results. The submitted theorem
uses only `propext`, `Classical.choice` and `Quot.sound`.

It also prints the axioms of separate results about matching in a fixed
order. Pantone's rule attains the largest possible domain in this class.
The definition is in [Optimal.lean](Triad/Optimal.lean), with the domain
and rejection estimates in [Extremal.lean](Triad/Extremal.lean) and
[LogMatch.lean](Triad/LogMatch.lean). The upper bound does not need these
side results.

## Sources

I built on [Jay Pantone's proof](https://github.com/jaypantone/superpermutation-lean-proofs/tree/1ec49f486dae4f5097cd97a739871c1adaad580b)
and [my earlier proof](https://github.com/jhalfar/superpermutation-almanac-lean/tree/442a1bd43afd0e9f2a9e98c2d9a201686a6d5b58).
The latter uses [Pantone's bound 66](https://superpermutations.com/b/66).
I used OpenAI Codex to develop the argument, formalize it and write the
documentation. Claude helped check the mathematics and the text.

[SOURCE.tsv](SOURCE.tsv) tracks the Lean files through those batches.
[NOTICE](NOTICE) gives the credits and licence details. The
[project checksums](checks/project.sha256) cover the inputs to the build
and the inherited notices. Each submission replaces the previous proof
files on `main`. [RESULTS.md](RESULTS.md) links to earlier batches.
