# N1 affine core-to-child subset middleware (2026-09-26)

`N1AffineCoreChildSubset20260926.lean` proves that every point of the
literal affine relative-interior core lies in its canonical child, and that
the anchored core cross-image is contained in the corresponding anchored
canonical cross-image. These are direct set-theoretic allocation bridges.
They do not prove candidate coverage, boundary nullity, COV, Hausdorff
transport, or physical image identification.

Focused verification:

```text
lake env lean Research/NoiseSelectedRectification/N1AffineCoreChildSubset20260926.lean
```

The declarations use only `propext`, `Classical.choice`, and `Quot.sound`.
