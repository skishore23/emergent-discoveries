# Conjecture: Image deficit for symmetric shared square tables

> **Research manuscript for review.** The Lean modules, replay records,
> and scope reviews document the verification completed so far.
> Formal publication approval is pending.

Each sender on a square evaluates the same table on its two endpoint
labels. For rows \(x,z\) and columns \(y,w\), the receiver sees the
ordered word
\[
(f(x,y), f(x,w), f(z,y), f(z,w)).
\]
For a symmetric table, transposition pairs native inputs with the
same ordered word whenever the off-diagonal symbols agree. The
other diagonal gives a second involution. Their intersection can
reach at most \(n^2\) ordered words, so the two collision counts add
at leading order.

## Checked statement

For any \(n\) and any symmetric \(f:[n]^2\to[n]\), let \(\Delta\)
be \(n^4\) minus the number of distinct ordered words. The image
includes all original assignments, including repeated labels. Then
\[
  3n^4+2n^2\le(n+1)\Delta+7n^3.
\]
In particular the leading normalized deficit is at least three in
the symmetric class. Separate permutations of the two input
alphabets preserve the original image, so the result also applies
when they make the table exactly symmetric.
[Exact Lean statement](formal/SymmetricSquareSpec.lean) ·
[Generated claim](formal/CLAIM.txt)

The unrestricted trace-shift construction attains coefficient three
along powers of two. In the unrestricted class the leading lower
bound is two. Whether the symmetric class has a matching
construction remains open in this study.
[Trace-shift draft](https://github.com/skishore23/emergent-discoveries/pull/23) ·
[Shared-function relay](https://arxiv.org/html/1012.5224v3#S6)

## Reproduction

The exact statement was reviewed and pinned before proving it. The
clean Lean 4.36.0 build with Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842 used warnings as errors.
Separate kernel replay passed for all six modules. The axiom list
is propext, Classical.choice and Quot.sound.

Run the following with the pinned Mathlib dependency cache built:

    ./formal/replay_lean.sh /path/to/mathlib /path/to/lean/bin

[Scope review](formal/SCOPE-REVIEW.md) ·
[Clean build and kernel replay](formal/FULL-REPLAY.log) ·
[Independent post-build review](formal/POST-BUILD-REVIEW.md)
