# An explicit error bound for superpermutation length

This is one Lean submission to the [Superpermutation Almanac](https://superpermutations.com).
Each batch replaces the proof files of the previous batch. See [RESULTS.md](RESULTS.md) for earlier results.

## The bound

Write $S(n)$ for the minimum length of a word on $n$ symbols containing every
permutation as a contiguous substring. Put

```math
B(n)=n!+(n-1)!+(n-2)!+2(n-4)!.
```

For every $n\ge 2^{262144}$ I prove

```math
|S(n)-B(n)|\ \le\ (n-4)!\,
\frac{2^{128}(\ln n)^{13}\exp\!\left(\sqrt{9\ln 2\,\ln n}\right)}{\sqrt n}.
```

The logarithms are natural. After division by $(n-4)!$ the error allowance is
$n^{-1/2+o(1)}$. The improvement is on the upper side. I use the existing
Fritsch–Halfar lower bound for the other side.

I started from [Jay Pantone's proof of bound 66](https://superpermutations.com/b/66).
It gives an allowance of $`n^{-1/3}\exp(\sqrt{192\ln 2\,\ln n})`$ for
$`n\ge 2^{50\,466\,870}`$. [ExplicitCompare.lean](Sharp/ExplicitCompare.lean)
proves that the new allowance is strictly smaller throughout that range.
It also bounds the new allowance by $n^{-63/128}$ from $2^{262144}$ on,
and by $n^{-887/1776}$ throughout the range of bound 66.

## What changed

The construction has to distinguish two choices of cuts even when a
comparison loses information about their positions. I use a check for
one deletion on a list of dyadic levels to locate a missing cut.
For the remaining ambiguity I encode the gaps between cuts. A sum of
alternate gaps modulo $L$ lets me use just the quotient of a gap by $L$
in the grid path. A quadratic identity then recovers the displacement.

* [Locator](Sharp/Locator.lean), [VT](Sharp/VT.lean) and
  [Family](Sharp/Family.lean) connect the deletion check to the
  cyclic comparisons. The check uses the nonbinary deletion code idea
  of Tenengolts.
* [Syndrome](Sharp/Syndrome.lean), [Lifting](Sharp/Lifting.lean),
  [Resolution](Sharp/Resolution.lean) and [Colors](Sharp/Colors.lean)
  prove that the gap checks separate the required pairs.
* [Survivors](Sharp/Survivors.lean) and [Select](Sharp/Select.lean)
  count the choices that remain. [Program](Sharp/Program.lean),
  [Block](Sharp/Block.lean) and [Stage](Sharp/Stage.lean) use the
  earlier construction to produce a covering word.
* [Explicit](Sharp/Explicit.lean) gives an integer parameter bound.
  [Logs](Sharp/Logs.lean) gives the displayed error.
  [ExplicitSubmission](Sharp/ExplicitSubmission.lean) translates the result
  to the Almanac definitions.

## Verification

[AlmanacSolution.lean](AlmanacSolution.lean) states one custom theorem,
`AlmanacSubmission.explicit_half_with_remainder`. It gives the existence
of a covering word of length at most the stated upper bound. The lower
bound holds for every covering word. The hypothesis `262144 ≤ Nat.log 2 n` is equivalent to
$n\ge 2^{262144}$.

The project uses Lean 4.35.0 and Mathlib at
`56a005855ea17e0b0958f73ec801ae140b0a1679`. With the dependencies available, run

    lake build AlmanacSolution
    lake env lean Verification.lean

The theorem uses only `propext`, `Classical.choice` and `Quot.sound`.
[checks/sources.sha256](checks/sources.sha256) lists the SHA-256 digests
of the Lean files.

## Sources

I developed this proof with OpenAI Codex. The project includes parts of
[Jay Pantone's checked commit](https://github.com/jaypantone/superpermutation-lean-proofs/tree/9259a3cb95bd8732dd8de23ada4bd58bdec4a5ba)
and the libraries it uses. [NOTICE](NOTICE) describes the changes.
[SOURCE.tsv](SOURCE.tsv) lists the modules and their origins.
The [upstream notice](upstream/NOTICE) and [licences](upstream/licenses/)
give the credits and terms for the inherited sources, including Xiaolong
Liu's preimage-chain library under CC BY 4.0.
