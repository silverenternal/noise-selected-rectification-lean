# Affine certified ball-provenance constructor (2026-09-27)

**State:** passed for the literal affine witness and actual finite-head theorem.

## Exact Lean-facing target

Define a wrapper around the existing
`CertifiedRadiusAnchoredSliceAllocation affineSheetNSRSSkeleton ...` with
fields `center : ℕ → Plane`, `parentRadius : ℕ → ℝ`, and

```text
∀ i, allocation.anchored.ambientCell i =
  disjointifyCover (fun k => ball (center k) (parentRadius k)) i.
```

Prove this wrapper is inhabited by replaying the existing certified-radius
constructor, retaining the `centers` selected by Lindelöf and setting
`parentRadius i` to the minimum of (a) its reciprocal-grid canonical source
radius and (b) its chosen common-window ball radius. The existing
`slice_image_eq` and `local_area` certificates are copied from the same
constructor proof, so the wrapped allocation is literally one of its
certified outputs, with extra provenance rather than a proxy cover.

## Atomic proof path and predecessors

1. `P2NSRSCanonicalGridCOV` defines each canonical source as a literal
   `localCOVCellSource`, itself a metric ball centered at the anchor.
2. `N1CertifiedRadiusAnchoredAllocation20260925` chooses each common window
   as a metric ball at the same anchor, then obtains countably many centres
   and disjointifies the refined source windows.
3. `N2AffineBallDisjointificationTrace20260927.sameCenter_ball_inter_eq_ball_min`
   identifies each refined source window with one ball at the minimum radius.
4. Retain the same measurable tangent preimage cell and local-area
   certificate as the original constructor. The new `hball` field follows by
   substitution into the exact `disjointifyCover` definition.
5. Apply `hasAENormalIndicatorTrace_disjointifiedBall` and the actual
   certified-cell DCT to every cell. Combine with the physical `HasSum = 1`
   and the actual full evidence limit for a scoped finite-head theorem with
   no caller-supplied trace or ball provenance.

## Failure gate

An arbitrary inhabitant of the old certified structure can retain the area
and zero-fibre image fields while changing off-fibre ambient cells. Therefore
the ball provenance is an existential construction output, not a theorem for
all old-structure inhabitants. The open-cover countermodel shows why
dropping this provenance would make the fixed-cell limit false.

## Implemented result and verification

`N2AffineCertifiedBallProvenanceConstructor20260927.lean` proves
`exists_affineCertifiedBallProvenance` by replaying the original constructor
and retaining the exact parent-ball sequence. It then proves
`exists_affineCertifiedAllocation_actualFiniteHead`: there exists a certified
affine allocation whose actual full Gaussian evidence divided by noise is
eventually approximated by one finite head of its actual ambient-cell
likelihood integrals at every positive tolerance. This theorem has no
caller-supplied ball-provenance, a.e. trace, finite-noise tail, or `G_q`
coefficient-equality premise. It does not assert the analogous conclusion
for arbitrary abstract certified allocations or general NSR-S.

`lake env lean Research/NoiseSelectedRectification/N2AffineCertifiedBallProvenanceConstructor20260927.lean`
passed. Both `#print axioms` reports contain only `propext`,
`Classical.choice`, and `Quot.sound`.
