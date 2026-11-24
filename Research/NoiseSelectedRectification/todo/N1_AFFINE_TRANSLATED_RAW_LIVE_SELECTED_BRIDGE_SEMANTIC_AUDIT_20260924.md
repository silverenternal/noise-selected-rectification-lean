# N1 affine translated-raw/live-selected bridge semantic audit (2026-09-24)

## Status

`passed_scoped`.

The focused serial replay passed after adding the two literal defining
namespace imports/opens for `residualGaussianLikelihood` and `SourceNormal`.
No theorem object or statement changed in that repair.

## Verdict

The current definitions are not definitionally identical.

The explicit physical weight at the aligned anchored centre reduces to

```text
affineExplicitRawDensity (z - centre).
```

The aligned physical numerator reduces to

```text
ofReal ((prior.normalizingConstant * gaussianWeight z)
  * residualGaussianLikelihood epsilon z).
```

No current theorem equates these functions on `P.cell`.  Their parameters
also differ materially: the explicit weight contains no `prior` or `epsilon`,
whereas the aligned numerator contains both.

The selected coordinate density differs further: it contains the determinant
of the actual strict-IFT selected local inverse and the frozen derivative
Haar factor.  The explicit global chart is measure preserving, but no theorem
identifies that global inverse with the selected inverse on `P.cell`.

## Exact typed gap

With the existing selected inverse-COV identity `hCOV`, the new equivalence
theorem proves:

```text
explicit mass on P.cell = live selected product mass
iff
explicit mass on P.cell = aligned physical numerator mass.
```

Both physical integrals use the same `P.cell` and ambient `volume`.  The live
integral uses the exact canonical selected product cell and its literal
normal/tangent product volume.  The centre is exactly
`affineAnchoredStratumCenter P.R.A 0`.

Thus the smallest missing bridge is pointwise equality of the two physical
weights on `P.cell`, or the corresponding same-cell integral equality.  A
proof of that bridge must calibrate the prior constant and noise scaling and,
if proved through coordinates, identify the selected inverse/Jacobian with
the explicit chart on the same domain.

## Posterior normalization

`affineAlignedLiveInverseCOVDensity` is an unnormalized inverse-COV numerator.
The actual posterior law additionally divides by its evidence.  Therefore an
identification with a normalized posterior density requires a separate
normalizer theorem; neither the explicit closure nor this bridge supplies it.
