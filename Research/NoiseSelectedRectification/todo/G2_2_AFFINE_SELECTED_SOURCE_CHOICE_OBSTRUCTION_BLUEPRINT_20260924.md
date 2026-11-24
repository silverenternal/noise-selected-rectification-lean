# G2-2 affine selected-source choice obstruction and explicit override blueprint

## Exact obligation

The open Phase-01 premise is
`HasAffineSelectedSourceBallTransport`: a reciprocal-grid ball contained in
the literal `rankSelectedOrthogonalProductChart ... q` source must remain
contained in the literal selected source after horizontal translation of
`q`, at the same radius.

The selected chart unfolds through
`ImplicitFunctionData.toOpenPartialHomeomorph` and
`HasStrictFDerivAt.toOpenPartialHomeomorph`.  The latter defines its source as
`Classical.choose hf.approximates_deriv_on_open_nhds`.  Its public theorem
only states that the base point belongs to this source.

## Atomic proof / falsification gates

1. Prove a typed API obstruction: the identity homeomorphism on `Real` and
   its restriction to `Metric.ball 0 1` have the same total to-function and
   both contain the base point, but have unequal sources.  This shows that
   to-function equality, local inverse validity, and base membership do not
   determine a local-equivalence source.
2. Record the exact chosen-source normal form of the strict-IFT chart.  This
   identifies the missing datum as naturality of the chosen open witness,
   rather than affine residual algebra or proof irrelevance.
3. Construct an explicit global affine chart/region with source `Set.univ`
   and prove an unconditional near-level nonescape statement for that
   redesigned region.
4. Audit whether the redesigned region is definitionally or propositionally
   the old `canonicalPhysicalRegion`.  It must not be fed to consumers of the
   old literal region without a separate equality/subset theorem.

## Predecessors

- `G2_2AffineCanonicalCertificateSourceTransport20260924`
- `G2_2AffineSheetTranslationAtom20260923`
- Mathlib `Analysis.Calculus.InverseFunctionTheorem.FDeriv`

## Retirement condition

Retire the obstruction only if a theorem is proved about the actual
`Classical.choose` source showing horizontal translation naturality, or if
the canonical cell definition is deliberately changed to use the explicit
global affine chart and all literal downstream consumers are replayed.

