# Evidence: finite-noise observable-family limit

The conditional composition theorem is implemented in
`P3FiniteNoiseObservableLimit.lean`:
`tendsto_package_of_eventual_observable_reassembly`.

It was checked from the repository root with:

```text
lake env lean Research/NoiseSelectedRectification/P3FiniteNoiseObservableLimit.lean
```

The check succeeded after compiling its two imported interfaces.  The
`#print axioms` output is exactly `propext`, `Classical.choice`, and
`Quot.sound`; no `sorryAx` occurs.  The theorem remains conditional on
pointwise probability certificates, eventual equality for every unit-BL test,
and the witness BL limit.  It therefore does not establish the NSR-S global
posterior limit or any geometric allocation statement.
