# Route-A certified-cell transport and ratio evidence (2026-09-26)

## Lean artifact

`N2N3CertifiedCellTransportRatio20260926.lean`

The theorem `VPSP.N2N3CertifiedCellTransportRatio20260926.certified_cell_transport_bound_and_ratio`
composes two already verified interfaces into one certified-cell result.  Given a
measurable embedding `f`, a source measure `μ`, a target measure `ν`, and the
explicit domination certificate `ν ≤ C • Measure.map f μ`, it proves source-null image transport under an explicit absolute-continuity certificate and the
quantitative image integral estimate

```
∫⁻ y, g y ∂(ν.restrict (f '' s)) ≤
  C * ∫⁻ x, g (f x) ∂(μ.restrict s).
```

It also proves `ν (f '' s) = 0` from `μ s = 0` and `ν ≪ Measure.map f μ`.

For the same certified cell, explicit one-cell numerator/denominator
identities, cell limits, cemetery limits, and a nonzero limiting denominator
produce the corresponding finite-head posterior ratio limit.

## Scope and limits

This is Route A's shortest certified-cell interface.  The physical measure
certificate is a caller premise; the theorem does not identify Hausdorff or
coarea measure, construct an NSR allocation, prove a generic fixed-cell
small-noise limit, or close the countable N6 theorem.  No QTDS/JMAA/R4/R7
claim is included.

## Verification

Focused command:

```
lake env lean Research/NoiseSelectedRectification/N2N3CertifiedCellTransportRatio20260926.lean
```

The proof uses only the trusted axioms already accepted by the project:
`propext`, `Classical.choice`, and `Quot.sound`.
