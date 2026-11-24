# Capped actual physical intrinsic limit evidence

`P2ActualPhysicalIntrinsicLimit.lean` now proves
`exists_actualPhysicalRectangle_positive_intrinsic_test_limit_le`.

For every literal clean stratum point and every positive real `cap`, it
returns a single `r` satisfying `0 < r` and `r <= cap`, such that:

* the literal actual zero-slice Hausdorff charge for the constant test is
  strictly positive and integrable;
* every continuous test has the physical small-noise limit on the physical
  rectangle at exactly that `r`;
* the limiting coefficient is the literal weighted Hausdorff slice integral
  at exactly that `r`.

Focused verification:

```text
lake env lean Research/NoiseSelectedRectification/P2ActualPhysicalIntrinsicLimit.lean
```

completed successfully on 2026-09-14. The module's axiom reports for both
the old endpoint and the new capped endpoint contain only `propext`,
`Classical.choice`, and `Quot.sound`.

This supplies a local common-radius interface. It does not prove that a
radius can be shared across different allocated cells, nor a physical-cell to
one-intrinsic-`G_q` summable comparison.
