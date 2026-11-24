# G4 OU contraction first-order atom evidence (2026-09-12)

## Verification

From the repository root, run:

```text
lake env lean Research/NoiseSelectedRectification/OUContractionFirstOrder.lean \
  -o /tmp/OUContractionFirstOrder.olean
```

Observed exit code: `0`.

The file's explicit `#print axioms` output for the three limit/theorem targets
lists only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` occurs.

## Certified content

For `0<c<1`, the retained scale secant equals
`-(1 + sqrt (1-c))⁻¹`, hence tends to `-1/2` as `c → 0⁺`.  The contracted
centre secant is exactly `((1-t) * retainedScaleSecant c) • x`, and therefore
tends to `(-(1-t)/2) • x`.

## Limit of the evidence

This is a local deterministic first-order identity.  It supplies one candidate
component for a future generator calculation, while the posterior quotient,
domain/closure, and global analytic estimates remain open; G4-1 therefore
remains blocked.
