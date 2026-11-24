# G2-2 actual residual-tail mass transport (2026-09-19)

`G2_2ActualTailMassTransport20260919.lean` proves the missing analytic
direction after the existing set bridge.  The literal near-level residual
tail is contained in the canonical allocated residual tail.  For every
nonnegative integrable posterior, the canonical-tail integral tending to zero
therefore implies the literal-tail integral tends to zero by restricted
measure monotonicity and `squeeze_zero'`.

The theorem does not assume the unproved reverse inclusion or identify the
two tails as equal.  It can be composed with the existing canonical local
Gaussian-envelope theorem, so the physical-tail definition no longer blocks
the decay transfer once that envelope is available.

Validation:

```text
lake build Research.NoiseSelectedRectification.G2_2ActualTailMassTransport20260919
lake env lean Research/NoiseSelectedRectification/G2_2ActualTailMassTransport20260919.lean
```

The module is registered in `lakefile.lean` and the trusted boundary.  G2-2
remains `in_progress`: the local Gaussian envelope and actual slice/image
realization are still separate obligations.

Final integrated replay: FlowA 9497 jobs; trusted boundary 12631 declarations;
coverage 363 cited / 847 closure; missing and uncovered both zero. The earlier
transient missing-OLean report is superseded by this successful replay.
