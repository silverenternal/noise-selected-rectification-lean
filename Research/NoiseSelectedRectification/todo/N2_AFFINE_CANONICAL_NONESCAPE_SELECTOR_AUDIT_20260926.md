# Affine canonical nonescape: selected-source transport audit (2026-09-26)

## Target and result

The target is an unconditional proof of
`HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton ...` for the **actual**
canonical physical region. It is not yet proved. Every theorem about the
actual promoted affine selected allocation that takes `hnonescape` remains
conditional on this F-side proposition; those statements must not be
described as fully instantiated affine witness results.

The exact reduction is already formalized in
`G2_2AffineCanonicalCertificateSourceTransport20260924.lean`:
`HasAffineReciprocalGridCertificateTransport` is equivalent to
`HasAffineSelectedSourceBallTransport`. The affine chart derivative is the
identity everywhere, and all reciprocal-grid certificate fields other than
selected strict-IFT source containment follow from the affine formulas.
`G2_2AffineSheetCanonicalNonescapeBridge20260923.lean` proves residual
capture and derives nonescape from one uniform grid certificate. The current
producer chain therefore stops specifically at transportation of a fixed
source ball for the **chosen** IFT chart along the noncompact horizontal
sheet.

## Why the selector is not controlled by existing local facts

Mathlib's `HasStrictFDerivAt.toOpenPartialHomeomorph` defines its source
using `Classical.choose hf.approximates_deriv_on_open_nhds` (in
`Mathlib/Analysis/Calculus/InverseFunctionTheorem/FDeriv.lean`). The
exported guarantee is that this chosen source is open and contains the base
point. It does not assert that the chosen source is maximal, a fixed-radius
ball, or equivariant under translation. Proving the affine formula for the
chart map and its derivative does not identify its selected source.

`N2AffineOpaqueSourceTransportCountermodel20260926.lean` gives a focused
Lean countermodel at exactly this logical boundary. For the identity
coordinate, let its source at `q` be the open ball of radius
`1/(|q|+1)`. Every source is open and contains its centre. At `q=0`, the
half-unit grid ball lies inside the source; after translation to `q=2`, the
same half-unit ball does not. Thus local openness, centre membership, and
the globally identity chart formula do not imply the required
`HasAffineSelectedSourceBallTransport`. This countermodel is **not** an
identification with Mathlib's actual chosen sources and does not prove
canonical nonescape false.

The earlier
`G2_2AffineCanonicalNonescapeOpenEnvelopeObstruction20260924.lean`
independently shows that an open envelope containing the whole noncompact
zero fibre with pointwise positive balls need not contain any uniform
residual strip. The new atom pinpoints failure of fixed-index source-ball
translation rather than repeating only the open-envelope conclusion.

Focused check:

```sh
lake env lean Research/NoiseSelectedRectification/N2AffineOpaqueSourceTransportCountermodel20260926.lean
```

Exit `0`; the printed theorem uses only `propext`, `Classical.choice`, and
`Quot.sound`.

## Next admissible proof step

An unconditional closure must establish a theorem about **the actual
selected source** used by `rankSelectedOrthogonalProductChart`, such as a
uniform source-ball containment or the source-ball transport proposition.
One alternative is to replace the opaque IFT selector in the canonical-cell
construction by a specified translation-equivariant affine chart and prove
that the new canonical region has the required equivalence to the old one;
simply constructing a different cover does not discharge this proposition.
Until such a proof exists, the affine actual-allocation N2/N3 conclusions
are conditionally valid only.
