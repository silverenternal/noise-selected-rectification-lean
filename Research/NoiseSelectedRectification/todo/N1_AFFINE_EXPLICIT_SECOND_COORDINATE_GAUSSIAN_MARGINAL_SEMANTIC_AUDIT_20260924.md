# N1 affine explicit second-coordinate Gaussian marginal semantic audit (2026-09-24)

## Verdict

`passed_scoped` by focused kernel replay.

## Literal identity table

| Role | Object | Audit result |
|---|---|---|
| centre | `q : affineSheetPlaneStratum ()` | same fixed centre throughout |
| coordinate map | `affineExplicitProductChart q` | identical registered global chart |
| coordinate random variable | `(affineExplicitProductChart q z).2` | literal second projection |
| event | chart preimage of `univ ×ˢ S` | no enlargement or surrogate set |
| physical probability | `affineExplicitNormalizedPhysicalMeasure q` | identical registered law |
| coordinate probability | `affineNormalizedCoupledMeasure` | identical registered chart pushforward |
| coordinate density | `affineCoupledDensity a t` | unchanged coupled density |
| reference measure | `volume.prod volume` | unchanged coordinate reference |
| normalizer | `ENNReal.ofReal pi` | exact registered whole-plane mass |

## Fibre-integration audit

The proof reuses the checked literal identity

```text
∫⁻ a, affineCoupledDensity a t ∂volume
  = ofReal (sqrt pi) * affineUnitGaussianDensity t.
```

Symmetric set Tonelli is applied directly to `univ ×ˢ S`. Dividing by
the same total mass `pi` gives

```text
(sqrt pi / pi) exp(-t²) = pi⁻¹/² exp(-t²),
```

which is proved pointwise equal to Mathlib's `gaussianPDF 0 (1/2)`. No
asymptotic approximation, envelope, or replacement density is used.

## Event and pushforward audit

The physical event is definitionally the preimage of `univ ×ˢ S` under
the same chart. For the one-dimensional pushforward, the proof separately
checks that the preimage of `S` under the literal second-coordinate random
variable equals that physical event. The arbitrary-Borel-set identity is then
upgraded to

```text
Measure.map (affineExplicitSecondCoordinate q)
  (affineExplicitNormalizedPhysicalMeasure q)
  = gaussianReal 0 (1/2).
```

The mean `0` and variance `1/2` follow from this measure equality and
Mathlib's Gaussian moment theorems.

## Semantic boundary

This is a theorem about the second-stage explicit translated-raw law. It is
not a theorem about the old JMAA/QTDS manuscripts, a live selected inverse-COV
posterior, a canonical-cell restriction, or a generic NSR-S law.

The theorem identifies only the second marginal. Together with the separately
proved first marginal it gives the two marginal variances, but it does not
prove that the chart coordinates are independent. In fact the coupled density
contains a cross term. The off-diagonal covariance `-1/2` and any
determinant-one-shear product-law statement remain separate proof obligations.
