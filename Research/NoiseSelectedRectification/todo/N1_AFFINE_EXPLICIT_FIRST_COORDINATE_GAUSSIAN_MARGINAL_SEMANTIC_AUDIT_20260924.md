# N1 affine explicit first-coordinate Gaussian marginal semantic audit (2026-09-24)

## Literal identity table

| Role | Object | Audit result |
|---|---|---|
| centre | `q : affineSheetPlaneStratum ()` | same fixed centre throughout |
| coordinate map | `affineExplicitProductChart q` | identical registered global chart |
| event | chart preimage of `S ×ˢ univ` | no enlargement or surrogate cell |
| physical numerator | `affineExplicitFibrewisePhysicalWeight q` | identical translated-raw weight |
| coordinate numerator | `affineCoupledDensity a t` | definitionally paired with that weight |
| physical base measure | ambient `volume` | identical base measure |
| coordinate base measure | `volume.prod volume` | identical measure in the registered COV |
| normalizer | `ENNReal.ofReal pi` | exact registered whole-plane normalizer |
| probability law | `affineExplicitNormalizedPhysicalMeasure q` | identical registered law |

## Algebra audit

The only new density decomposition is the pointwise identity

```text
exp(-(a²+2*a*t+2*t²))
  = exp(-a²/2) * exp(-2*(t+a/2)²).
```

The second factor is integrated after an ordinary Lebesgue translation; its
mass is exactly `sqrt(pi/2)`.  Dividing by the already established normalizer
`pi` gives `1/sqrt(2*pi)`.  There is no asymptotic replacement, inequality,
or change of Gaussian convention.

## Transport audit

The arbitrary-set transport uses the indicator of the literal physical
preimage and the already proved measure-preserving inverse of the same chart.
The chart right-inverse theorem converts that indicator to the indicator of
the exact product event `S ×ˢ univ`.  Set Tonelli then integrates the actual
second coordinate without changing the first-coordinate set.

## Semantic boundary

The conclusion concerns the second-stage explicit translated-raw law.  It is
not a theorem about the older JMAA/QTDS work, a live selected inverse-COV law,
or a generic NSR-S posterior.  It proves neither a selected-density equality
nor a canonical-region restriction.  The fixed-cylinder corollary is an exact
formula for the same physical chart preimage and is not a uniform live-tail
claim.
