# Generic closed-grid derivative oscillation

Date: 2026-09-25

`N1GenericClosedGridDerivativeOscillation20260925.lean` repairs the missing
derivative-modulus atom without changing `NSRSFibreSkeleton` or any existing
radius API.

`IsClosedIntegerDerivativeOscillationCertificate` uses the reciprocal
closed ball of radius `1 / (n + 1)` and requires

```text
norm(DF(z) - DF(x)) <= gluedPivotDerivativeCramerScale(F,x) / 2.
```

Existence is derived from the existing `C²` hypothesis and positivity of the
existing pivot Cramer scale.  The certificate is monotone in `n`, so
`canonicalClosedDerivativeOscillationIndex` selects its least witness.
`closedGridDerivativeStrengthenedUsableRadius` is the minimum of the old
`closedGridDerivedUsableRadius` and this new derived reciprocal-grid radius;
the old API and every old upper-radius fact remain valid.

On that strengthened radius the module proves:

1. the displayed derivative oscillation bound;
2. preservation of half the Cramer lower scale for the live derivative on
   the base normal space;
3. preservation of the same half-scale for the frozen projected residual
   derivative; and
4. strict positivity of its fixed-base normal Gram factor.

The third result is the quantitative stable-submersion fact that was absent
from the previous closed-grid data.  It is stronger than qualitative
continuity and its constant is entirely expressed by the existing pivot
Cramer field.

The next determinant-level step is now isolated: convert

```text
(sigma / 2) * norm(v) <= norm(B_z v)
```

on the fixed base normal space into the dimension-aware product bound for
`normalGramFactor B_z`, and combine it with an upper singular-value bound for
the live forward restriction.  The current rectangular-Gram API exposes the
product formula but has no theorem performing this lower-scale-to-product
conversion.  Positivity is proved now; the explicit forward/frozen ratio
constant still requires that finite-dimensional determinant perturbation
lemma.

Focused compilation succeeds.  All exported results depend only on
`propext`, `Classical.choice`, and `Quot.sound`; there is no `sorryAx`.
