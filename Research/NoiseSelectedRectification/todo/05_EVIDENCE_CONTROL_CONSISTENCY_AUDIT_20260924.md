# 05 evidence-control consistency audit (2026-09-24)

Audited registered modules:
`R7CriticalFullPosteriorEscapeDensity20260924`,
`R7FullCandidateTriangleL1Bridge20260924`,
`G1_2AffineSingleChildSelectorCriterion20260924`,
`G2_2AffineSelectedSourceFiniteHeadRadius20260924`,
`G2_2AffineRawFrozenSeedBridge20260924`,
`R7FullPosteriorEscapeReferenceDensity20260924`, and
`R7FixedReferenceSignedVariationBridge20260924`.

Each is listed in both `lakefile.lean` and `scripts/NSRTrustedBoundary.lean`;
its evidence/ledger record uses its registered name and retains the local or
conditional scope.  The only evidence-control omission found was a standalone
blueprint for the fixed-reference signed-variation bridge.  It is supplied as
`R7_FIXED_REFERENCE_SIGNED_VARIATION_BLUEPRINT_20260924.md`.

No audit record supports an enlarged claim: the triangle bridge does not make
candidate equal full; selector and finite-radius modules do not produce their
missing global premises; raw frozen seed is synthetic/conditional; and R7
full-reference/critical density modules do not prove uniform asymptotics,
conventional TV, or Scheffé.

## Refresh after latest R7/G2 registrations

The following current modules were checked against both registration surfaces:
`R7CriticalFullPosteriorEscapeDensity20260924`,
`R7FullPosteriorEscapeReferenceDensity20260924`,
`R7FullPosteriorCriticalNormalMarginal20260924`,
`R7ManuscriptEpsilonLogParameter20260924`,
`R7RescaledNormalGaussianIntegral20260924`,
`R7TargetSquareFibreENNReal20260924`,
`R7TargetJointSquareFibreENNReal20260924`,
`R7FullPosteriorJointFibreENNReal20260924`,
`R7EscapeCoordinateAlgebra20260924`,
`R7CriticalFullEscapeReferenceFibreENNReal20260924`,
`R7CriticalEquation17LikeDensity20260924`,
`R7CriticalEscapeHGAlgebra20260924`,
`R7BoolSignMarginalAlgebra20260924`,
`R7BoolSignMarginalMeasure20260924`,
`R7FixedReferenceSignedVariationBridge20260924`,
`R7FullCandidateTriangleL1Bridge20260924`, and
`G2_2AffineSelectedSquareRawFrozenCOV20260924`.

Every listed module is imported by `scripts/NSRTrustedBoundary.lean` and
listed by `lakefile.lean`. The audit found and repaired missing standalone
workflow records: the selected-square COV blueprint; audits for the critical
full escape density, scalar epsilon/log conversion, escape-coordinate algebra,
and Boolean-sign algebra/measure modules; two selected-coordinate blueprints;
and the finite-head-radius audit. These records preserve existing local
scopes and do not promote any parent gate.

The newest registered-tree replay evidenced by the selected-square COV is
9,829 build jobs, 14,597 trusted declarations, and coverage
544 cited / 1,179 closure / 0 missing / 0 uncovered, snapshot SHA-256
`a34340c95c0ed6f00c7fb9c0a6206bae23cb397f1324ca9f93c31b36d1a21276`.

## R4 right weighted-halfline transport registration

`R4BranchAdaptedRightWeightedHalflineIntegralTransportAtom20260924` is listed
in `lakefile.lean` and imported by `scripts/NSRTrustedBoundary.lean`.  Its
blueprint, semantic audit, and replay evidence use that exact registered name.
They retain source `Ici(L/2)`, endpoint `rightPowerScale L m n*(L/2-L)`, and
the exact Jacobian and weight factors.  They claim no left/right combination,
global moment, normalizer, or display-(13) result.

## R4 weighted-halfline reassembly registration

`R4WeightedHalflineReassembly20260924` is listed in `lakefile.lean` and
imported by `scripts/NSRTrustedBoundary.lean`.  Its semantic audit and replay
evidence use that exact registered name.  The theorem explicitly consumes
global integrability of the literal weighted kernel and partitions with
`Iic (L/2)` and `Ioi (L/2)`, which are disjoint and cover `univ`; no singleton
correction occurs.  The existing right `Ici` transport is not an equality for
this strict right restriction, so a consumer may use it only via separately
proved nonnegative restriction monotonicity.  No profile estimate,
display-(13), normalizer, or global moment conclusion is registered.

## R4 weighted scale algebra registration

`R4BranchAdaptedWeightedScaleAlgebraAtom20260924` is listed in `lakefile.lean`
and imported by `scripts/NSRTrustedBoundary.lean`. Its blueprint, semantic
audit, and evidence use the same module name. The three exported scalar
identities assume only `L>0` and convert the existing left/right factors to
the stated explicit `Real.rpow` exponents. They make no integral, ratio,
display-(13), or normalizer claim.
