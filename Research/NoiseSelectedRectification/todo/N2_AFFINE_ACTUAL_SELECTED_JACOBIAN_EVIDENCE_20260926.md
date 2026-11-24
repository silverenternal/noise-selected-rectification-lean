# N2 affine selected whole-image Jacobian atom (2026-09-26)

## Blueprint and dependencies

The intended finite-noise weighted estimate must apply to the actual
`nearLevelCanonicalAllocatedCell`, its actual selected chart image, and the
same Gaussian prior.  Its immediate predecessors are the existing exact
whole-cell inverse COV, the affine identity for the canonical chart, and the
selected residual normal-Gaussian inequality.  The local obligation here is
to remove the canonical reciprocal-grid determinant constant in the literal
affine witness.

`N2AffineActualSelectedJacobian20260926.lean` proves:

1. The actual selected affine chart has Fréchet derivative `id` at **every**
   physical point.
2. The actual selected inverse-COV Jacobian is exactly `1` for every cell
   index and coordinate point.
3. On each actual selected chart image, its full Gaussian-prior COV density
   is bounded by `prior.normalizingConstant` times the normal projected
   Gaussian, uniformly in the cell index and all positive noise scales.

The first two conclusions follow from the previously proved global chart
identity `chart(z) = z - x_n`; the third also uses the existing true-residual
normal comparison and the bound `gaussianWeight(z) ≤ 1`.

## Focused verification

From the repository root:

```sh
lake env lean Research/NoiseSelectedRectification/N2AffineActualSelectedJacobian20260926.lean
```

This command exits `0`. All three `#print axioms` reports contain only
`propext`, `Classical.choice`, and `Quot.sound`.

## Exact next interface and failure gate

This result gives an epsilon-independent **normal** coefficient
`D = prior.normalizingConstant`, but `G(t) = 1` is not integrable over the
unbounded tangent line. On any finite tangent base it is integrable, though
the sum of the resulting unweighted base volumes is not supplied by the
already proved `G_q` budget. The chart is `z ↦ z - x_n`, so its tangent
coordinate is relative to the selected base. To connect the whole-image
majorant to `G_q`, one must prove the physical Gaussian comparison with the
base shift (schematically `G_n(t) = exp(-‖x_n + t‖²/2)` after the genuine
orthogonal coordinate identification), and then control the countable
off-fibre tangent projections using the **same allocation**. The current
zero-section `G_q` budget alone does not give this off-fibre projection
control. Therefore the global weighted majorant and posterior limit stay
`blocked`; this atom does not claim them.
