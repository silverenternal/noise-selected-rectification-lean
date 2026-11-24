# N1 affine normalized coordinate-law semantic audit (2026-09-24)

## Verdict

`passed_scoped` by focused kernel replay.

## Literal-object checks

- Source measure is exactly
  `affineExplicitNormalizedPhysicalMeasure q`.
- Map is exactly `affineExplicitProductChart q`; the proof uses its registered
  inverse and right-inverse law.
- Every restricted physical event is the literal preimage of the identical
  coordinate event `S`.
- Both coordinate measures use `(volume : Measure ℝ).prod volume`.
- The density is exactly `affineCoupledDensity p.1 p.2 / ofReal π`, using the
  previously proved full mass `π`.

The result is centre-independent after applying the centre-dependent chart.
It does not assert that the untransformed physical laws at different centres
are equal.

## Non-claims

No theorem here identifies the explicit law with a selected local-inverse,
frozen-Haar, canonical-cell, or live posterior law.  No marginal Gaussian
formula, quantitative tail estimate, generic NSR-S theorem, PDE, or OU result
is inferred from the joint pushforward identity.
