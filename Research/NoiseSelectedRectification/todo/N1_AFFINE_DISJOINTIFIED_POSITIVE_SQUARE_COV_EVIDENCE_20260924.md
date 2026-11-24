# N1 affine disjointified positive-square COV evidence (2026-09-24)

## Authoritative source

`Research/NoiseSelectedRectification/N1AffineDisjointifiedPositiveSquareCOV20260924.lean`

## Theorem payload

- arbitrary-Borel-cell explicit global affine raw/frozen COV;
- exact COV on every ordered-disjoint positive square;
- parent-square raw-integral domination and finiteness inheritance;
- same-index base-footprint/joint-cell incidence restriction;
- same-cross-image area-certificate restriction;
- exact empty-cell obstruction at constant-radius encoded child `(0,1)`;
- fibrewise coordinate disjointification with Borelness, pairwise
  disjointness, and union reassembly.

## Replay status

Passed:

```text
lake env lean \
  Research/NoiseSelectedRectification/N1AffineDisjointifiedPositiveSquareCOV20260924.lean
```

The exported theorem audit reports only:

```text
propext
Classical.choice
Quot.sound
```

In particular, the constant-radius empty-cell obstruction uses kernel-checked
arithmetic and has no `native_decide` axiom.
