# R4 positive-separation uniform-ratio assembly — blueprint

## Lean-facing statement

For natural `m,n` with `m>0`, `n>0`, reals `α≥0` and `L≥0`, prove
`(∫ y, twoContactDistance L y ^ α * h m n L y) / H m n L` is bounded by the
maximum of two constants independent of `L`: the compact-envelope quotient and
the large-positive two-root quotient.

## Exact predecessors

* `R4CompactPositiveSeparationUniformRatio20260924`: literal numerator bound
  on `0≤L≤2`.
* `R4LargePositiveSeparationUniformRatio20260924`: literal numerator bound on
  `2≤L`.

## Atomic argument

Apply the total order split `L≤2 ∨ 2≤L`.  In each branch apply its predecessor,
then the corresponding `le_max_left` or `le_max_right`.  The shared endpoint
is valid in both statements, and `L=0` occurs only in the compact branch.

## Retirement/falsification gate

Retire or narrow this assembly if either imported numerator differs from
`twoContactDistance L y ^ α * h m n L y`, a denominator differs from `H m n L`,
or the two case hypotheses do not cover every `L≥0`.

## Scope

This is a nonnegative-separation middleware theorem only.  Negative reflection,
all-separation assembly, display (13), display (14), normalized-law, TV,
asymptotic, priority, and submission claims are outside it.
