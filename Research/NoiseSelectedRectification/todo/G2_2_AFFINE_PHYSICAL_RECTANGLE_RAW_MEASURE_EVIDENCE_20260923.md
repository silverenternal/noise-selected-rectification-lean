# G2 raw affine physical-rectangle finite-measure evidence

`G2_2AffinePhysicalRectanglePosteriorAtom20260923.lean` turns the already
literal raw affine physical rectangle into an actual finite weighted measure:

```lean
affinePhysicalRectangleRawMeasure R S :=
  (((volume : Measure ℝ).prod volume).restrict
    (affinePhysicalRectangle R S)).withDensity
    (fun p => affineCoupledDensity p.1 p.2)
```

For `0 ≤ R` and `0 ≤ S`, its total mass is exactly the coupled-density mass
on the same one-child allocated rectangle and satisfies

```text
rawMeasure R S univ
  ≤ ofReal (2 * R) * affinePhysicalRectangleSameChildSliceCharge R S
  = ofReal (2 * R) * ofReal (2 * S),
```

so `IsFiniteMeasure (rawMeasure R S)` follows.  A second theorem gives the
single scalar bound `rawMeasure R S univ ≤ ofReal (4 * R * S)`.

This composes the existing explicit coupled-density envelope, normal-window
constant, and the *same physical child* zero-normal section charge.  It is a
raw affine-coordinate likelihood measure.  It does not identify this measure
with an NSR-S posterior, establish its strict positive mass, normalize it to a
probability law, or transfer it to canonical `sliceCharge`.

Validation run:

```sh
lake build Research.NoiseSelectedRectification.G2_2AffinePhysicalRectanglePosteriorAtom20260923
```

The registered focused build completed at 8,805 jobs.  The module's four
exported theorem axiom reports contain only `propext`, `Classical.choice`, and
`Quot.sound`; they contain no `sorryAx`.
