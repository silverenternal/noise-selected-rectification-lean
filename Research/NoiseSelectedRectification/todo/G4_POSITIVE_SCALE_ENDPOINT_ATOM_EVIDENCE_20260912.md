# G4 positive-scale endpoint atom evidence (2026-09-12)

## Check

Command run from the repository root:

```text
lake env lean Research/NoiseSelectedRectification/BrenierStationarity.lean \
  -o /tmp/BrenierStationarity.olean
```

Exit code: `0`.

The file's explicit `#print axioms` output reports only:

```text
propext, Classical.choice, Quot.sound
```

for `positive_scale_eq_of_sq_eq` (through its packaged use) and
`commutingGaussian_scales_unique`; no `sorryAx` occurs.

## What this proves

Given strictly positive endpoint and target scales and equality of their
squares, the scales agree.  The indexed theorem performs this argument
coordinatewise for any index type.

## What remains open

The theorem does not establish positivity, square-variance equality, a
nonlinear OU generator, global endpoint convergence, or Brenier uniqueness
for NSR-S.  It is therefore recorded as a local G4 atom while G4-1 remains
blocked at the operator/domain and global estimate layer.
