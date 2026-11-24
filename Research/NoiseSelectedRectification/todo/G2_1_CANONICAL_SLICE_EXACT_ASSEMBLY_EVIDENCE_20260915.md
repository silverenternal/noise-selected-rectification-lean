# G2-1 canonical-slice exact assembly evidence

Date: 2026-09-15

## Checked atom

`P2NSRSCanonicalSliceExactAssembly.lean` compiles with no `sorry` and prints
only the standard trusted boundary (`propext`, `Classical.choice`,
`Quot.sound`).  It proves, for every ambient measure `mu`, the literal
identity

```text
mu(zeroFibre) = sum_n mu(allocated labelled zero-slice n).
```

The inputs are the existing Borel, pairwise-disjoint allocated slice family
and its exact `zeroFibre` union.  The specialization
`tsum_sliceCharge_eq_intrinsicMeasure_zeroFibre` says that the established
canonical `G_q` child charges are exactly the intrinsic measure of the true
zero fibre, rather than merely a bound by the ambient universe.

Verification from the Lake root:

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSCanonicalSliceExactAssembly.lean
```

## Role and boundary

This closes an accounting edge that is needed before a fixed-slice area or
physical-tail argument can be summed over the actual allocated bases.  It
makes no assertion about Hausdorff dimensions across labels, normal-tube
Jacobian/coarea, chart-image realization, or positive-noise ambient mass.
It therefore does not promote G2-1, G1-2, or G2-2.

The earliest unresolved G2-1 geometric edge remains the derivation of local
chart realization/area comparison for arbitrary allocated physical bases;
G1-2/G2-2 still additionally require a derived normal-section or physical
charge estimate.
