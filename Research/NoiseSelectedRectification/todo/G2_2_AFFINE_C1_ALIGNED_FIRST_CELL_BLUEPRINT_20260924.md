# Affine C1-aligned first-cell blueprint (2026-09-24)

## Atomic objective

Starting from the literal `AffineAlignedFirstNormalTubeCell P`, shrink only
its positive affine square radius so that the selected-chart image of the
new exact cell lies in the owned Euclidean ball supplied by
`exists_owned_euclideanLocalInverseC1Ball`.  Retain the same allocation `R`,
anchored centre, local-COV parameters, selected chart, canonical child
indices `(0,0)`, and same-cross-image area formula.

## Proof skeleton

1. Obtain the owned ambient preimage ball and inverse agreement/C1 ball at
   `P.R.A.allocation.anchored.center 0` and its literal `Unit` stratum proof.
2. Put a smaller global-coordinate square inside that ambient ball.
3. Restrict the selected-square criterion by cell monotonicity.
4. Restrict the `(0,0)` area certificate using monotonicity of the exact base
   footprint and its retained subcell area formula.
5. Package the refined aligned cell together with the coordinate ball,
   target containment, inverse agreement, and pointwise C1 regularity.

## Failure gate

Do not claim the original unshrunk `P.cell` lies in the C1 ball.  Do not
replace the selected chart by the global affine coordinate, change the
centre, allocation, child, measure, or inverse.  This atom closes only the
four geometric window inputs of physical inverse-COV; integrability and
measurability hypotheses remain separate.

## Acceptance

The focused Lean replay must pass without `sorry` or `admit`; printed axioms
must remain within the repository standard boundary.
