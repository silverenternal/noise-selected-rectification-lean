# G2-2 Jacobian-weighted linear transport evidence — 2026-09-23

## Registered source

`G2_2JacobianWeightedLinearTransport20260923.lean` is listed in both
`FlowAArchitectureProofs` source lists and imported by
`scripts/NSRTrustedBoundary.lean`.

## Focused verification

```text
lake env lean Research/NoiseSelectedRectification/G2_2JacobianWeightedLinearTransport20260923.lean
```

passed on 2026-09-23.  Its four `#print axioms` reports contain only
`propext`, `Classical.choice`, and `Quot.sound`; the focused source scan found
no `sorry` or `sorryAx`.  No global replay is claimed in this record.

## Checked statements

For a same-type finite-dimensional continuous linear equivalence `e`, the
module proves the exact restricted COV identity

```lean
Measure.map e ((volume.restrict C).withDensity fun _ =>
  ENNReal.ofReal |e.toContinuousLinearMap.det|) =
volume.restrict (e '' C)
```

and its ENNReal integral form.  Thus the absolute determinant belongs to the
source density and cannot be silently discarded.

For a cross-type continuous linear equivalence it proves only the always-valid
calibrated statement

```lean
Measure.map e (volume.restrict C) =
  (Measure.map e volume).restrict (e '' C)
```

and a corollary replacing `Measure.map e volume` by a target measure `κ` only
under the explicit premise `Measure.map e volume = κ`.

## Semantic boundary

The same-type determinant theorem does not compute a determinant between the
ambient space and the differently typed G2-2 normal×tangent coordinate space.
The cross-type theorem does not prove

```lean
Measure.map e volume = normalMeasure.prod tangentMeasure
```

for the rank-selected derivative equivalence.  That equality is the remaining
Jacobian/Radon--Nikodym calibration, including the frozen normal scales.  This
atom therefore does not instantiate `hpushforward` in
`G2_2RefinedEuclideanProductMeasureTransport20260923`, does not establish a
Gaussian coordinate-product identity, and supplies no cylinder, envelope,
base-charge, tail, or NSR-S conclusion.
