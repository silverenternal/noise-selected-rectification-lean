# G2-2 affine coupled rectangle certificate — 2026-09-23

## Question

Can the explicit affine coupled Gaussian model supply the finite tangent-base
integral that the frozen-Haar normal-tube interface requires, without
silently treating its coupled density as a product density?

## Kernel-checked atom

`G2_2AffineCoupledRectangleCertificate20260923.lean` proves:

```lean
lintegral_affineBaseWeight_Icc
  (S : ℝ) (0 ≤ S) :
  ∫⁻ t in Icc (-S) S, affineBaseWeight t ∂volume = ENNReal.ofReal (2 * S)
```

and packages it with the existing pointwise square-completion envelope and
finite normal-window estimate in
`affine_coupled_rectangle_certificate`.  On the literal rectangle
`[-R,R] × [-S,S]`, the package gives exactly:

1. `affineCoupledDensity a t ≤ affineNormalEnvelope a * affineBaseWeight t`;
2. normal-envelope mass at most `2R`; and
3. base-weight mass exactly `2S`.

Focused replay passed:

```text
lake env lean Research/NoiseSelectedRectification/G2_2AffineCoupledRectangleCertificate20260923.lean
```

Both declarations print only the standard Lean closure:
`propext`, `Classical.choice`, and `Quot.sound`.

## Scope and falsification boundary

The model density remains coupled through `(a + t)^2`; this atom proves an
envelope, never a density factorization.  It does not construct an
`NSRSFibreSkeleton`, identify an NSR-S local inverse with the affine model,
realize a canonical allocated rectangle, bound this base mass by a canonical
`sliceCharge`, or reassemble a tail.  Consequently it does not change the
G2-2/G2-3 parent status or support a posterior/BL claim.

## Remaining executable decomposition

The earliest real G2 bridge remains the globally linear Euclidean skeleton
realization listed in `G2_2_LINEAR_NSRS_SUBCLASS_REALIZATION_AUDIT_20260923.md`:

1. build the `2 → 1` Euclidean `NSRSFibreSkeleton` and its clean/ownership/
   nonescape certificates;
2. prove global coordinate/local-inverse identification on an explicit
   window;
3. supply a *new* rectangular allocation/cylinder interface, since the
   least-index allocation has a checked interior obstruction;
4. identify the live Haar-calibrated density with this affine envelope and
   derive the base-charge inequality; and
5. add finite/countable reassembly before any tail or BL theorem.

This finite-rectangle atom is an independently usable quantitative input to
step 4 once steps 1--3 identify the same coordinates and cell.

It is registered and included in the full replay: 9,681 build jobs, 13,442
trusted declarations, 531 cited / 1,031 local / 0 missing / 0 uncovered.
Snapshot `NSR_AUDIT_COVERAGE_SNAPSHOT_20260923_joint_lift_rectangle.json`
SHA-256: `d67f08523929a0c7e54d18934b7798a4f41d4ef31031d871567944b9ad34336a`.
