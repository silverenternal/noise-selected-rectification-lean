# Affine aligned live-product measurability blueprint (2026-09-24)

## Atomic objective

Prove global measurability of the literal
`frozenHaarPulledProductDensity e (affineAlignedLiveInverseCOVDensity P prior epsilon)`
used by aligned physical inverse-COV.  Keep the same selected strict inverse,
anchored centre, derivative equivalence, determinant, prior, and likelihood.

## Definition audit

The selected strict inverse is Mathlib's `HasStrictFDerivAt.localInverse`.
It is the inverse of an `OpenPartialHomeomorph`, implemented by `invFunOn`.
On the open IFT target it is continuous.  Off that target, `invFunOn_neg`
identifies it with one fixed `Classical.choice` point.  Thus its global
extension is a measurable piecewise-continuous function rather than an
unconstrained choice function.

Mathlib also proves `measurable_fderiv` for arbitrary maps between the
finite-dimensional ambient spaces.  Therefore the determinant factor is
globally measurable after the selected inverse itself is shown measurable.

## Proof skeleton

1. Expose the strict inverse's IFT `OpenPartialHomeomorph` and its fixed
   complement value.
2. Apply `ContinuousOn.measurable_piecewise` on the open target and its
   complement.
3. Compose the measurable inverse with the literal frozen derivative
   equivalence; combine measurable determinant, Gaussian, likelihood, and
   `ENNReal.ofReal` factors.
4. Pull the live density back through the exact `e.symm ∘ WithLp.toLp` and
   multiply by the constant Haar factor.

## Failure gate

Do not replace the strict local inverse by the topological chart inverse,
global affine inverse, or raw frozen seed.  If the complement value cannot be
identified by `invFunOn_neg`, record the global statement as blocked and fall
back to a measurable piecewise extension on the exact product cell.

## Acceptance

Focused Lean replay passes without `sorry` or `admit`, and printed axioms use
only the project standard boundary.
