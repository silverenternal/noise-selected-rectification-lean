# G2-3 concrete tail-decomposition obstruction (2026-09-19)

`G2_3ConcreteTailDecompositionObstruction20260919.lean` gives a fully
concrete finite-dimensional model on the compact interval `[0,1]`.  The full
law is the Dirac mass at `1`, the finite head is the Dirac mass at `0`, and
the coordinate observable is unit bounded-Lipschitz.  Its discrepancy is
identically `1`, so an identically zero scalar tail mass cannot satisfy the
observable-wise BL tail estimate.

This is not an NSR-S instance.  It records the exact missing interface:
physical-tail mass must come with a genuine measure decomposition or another
observable domination certificate.

Validation:

```text
lake env lean Research/NoiseSelectedRectification/G2_3ConcreteTailDecompositionObstruction20260919.lean
```

Final integrated replay: FlowA 9508 jobs; trusted boundary 12665 declarations;
coverage 374 cited / 858 closure; missing and uncovered both zero. The model is
abstract and is not an NSR-S counterexample.
