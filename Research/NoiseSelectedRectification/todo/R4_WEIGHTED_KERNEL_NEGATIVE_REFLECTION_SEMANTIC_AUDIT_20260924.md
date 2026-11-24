# R4 weighted-kernel negative-reflection semantic audit

Date: 2026-09-24

`R4BranchAdaptedWeightedKernelNegativeReflection20260924.lean` defines only
`weightedKernel m n L alpha y := twoContactDistance L y ^ alpha * h m n L y`.
It exports the following exact identities.

* `weightedKernel_neg_reflect` is the negation identity
  `W m n (-L) alpha (-y) = W m n L alpha y`.
* `integral_weightedKernel_neg_reflect` transports that identity through
  scalar Lebesgue negation.  It has no positivity hypotheses because it is an
  equality of total Bochner integrals; it does not establish finiteness.
* `weightedKernel_swap_translate` is the distinct parameter-swap identity
  `W n m (-L) alpha (y-L) = W m n L alpha y`.
* `integral_weightedKernel_swap_translate` transports it through the
  Lebesgue-preserving translation `y ↦ y-L`.

The parameter swap necessarily uses a translation, rather than the negation
map: negation preserves which root carries each exponent, whereas translation
interchanges the two roots.  These equalities are middleware for a later
negative-separation reduction.  They do not by themselves turn any
positive-separation bound into a negative-separation theorem: a later caller
must match its hypotheses, numerator, denominator, and chosen constant.
