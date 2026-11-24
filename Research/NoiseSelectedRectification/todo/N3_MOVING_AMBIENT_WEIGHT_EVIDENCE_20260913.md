# N3 moving ambient weight: implementation evidence

Artifact: `P2NSRSMovingAmbientWeight.lean`.
Blueprint: `N3_MOVING_AMBIENT_WEIGHT_BLUEPRINT_20260913.md`.

The new theorem
`tendsto_integralOn_rescaledNormalLikelihood_mul_ambientWeight` handles
`w(x + εu)` for any continuous ambient real weight, on a fixed intrinsic
normal closed ball. The earlier theorem accepted only a weight fixed in the
normal variable. Here local compactness derives the needed uniform bound;
there is no global boundedness hypothesis on w. The pointwise normal limit
comes from the literal residual and Taylor certificate.

Commands run from the Lake root:

```text
lake build Research.NoiseSelectedRectification.P2NSRSMovingAmbientWeight
lake env lean scripts/NSRTrustedBoundary.lean
```

Both exited 0. The focused target completed with 8723 jobs. The boundary
script explicitly imports and requires the new theorem, and checked 9837
VPSP declarations, allowing only `propext`, `Classical.choice`, `Quot.sound`.
Logs: `/tmp/nsr-moving-weight-build-20260913.log` and
`/tmp/nsr-moving-weight-boundary-20260913.log`.

Source SHA-256:
`8b6637198c1c584f84bed9177be1ae312c3ef7ccd15d321f6a97b158ebd09ea5`.
Audit script SHA-256 at this check:
`1287faa95d82f1a0077a8f9059060afac376ad616c367b3f0633f9dc99c9f57f`.

This is a new Lean proof, not a recheck of the earlier fixed-weight theorem.
It remains a straight-normal, fixed-domain result. The inverse-chart
Jacobian, expanding normal region, positive promoted-cell limit, and global
allocation tail are not established here. N3's general posterior theorem
therefore remains open.
