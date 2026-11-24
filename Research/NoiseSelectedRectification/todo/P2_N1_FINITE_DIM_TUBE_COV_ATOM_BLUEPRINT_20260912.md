# N1 finite-dimensional tube COV atom — blueprint

## Scope

This atom is the square, finite-dimensional change-of-variables step that can
be used after a concrete tangent-normal product chart has been constructed.
It is deliberately weaker than the missing fixed-level nonlinear
area/coarea/disintegration theorem: its source and target have the same
finite dimension and its density is the literal absolute determinant of the
supplied chart derivative.

## Lean target

`P1FiniteDimensionalTubeJacobian.lean` exports:

* `integralOn_image_eq_integralOn_abs_det_fderiv_mul`;
* `integrableOn_image_iff_integrableOn_abs_det_fderiv_mul`.

The hypotheses are a measurable source, within-set Fréchet derivatives on
that source, and injectivity of the chart.  The conclusion is obtained from
Mathlib's finite-dimensional image COV theorem.

## Boundary

The atom does not provide a rectangular Gram/coarea factor, a Hausdorff fibre
measure, or an evaluation of an almost-everywhere coarea formula at the
distinguished target.  Those remain G2-1/N1 obligations.  In particular, the
ambient determinant may only be used for an actual square product chart.

## Promotion rule

Promote only with the focused Lean command and `#print axioms` output showing
the trusted boundary (`propext`, `Classical.choice`, `Quot.sound`) and no
`sorryAx`.
