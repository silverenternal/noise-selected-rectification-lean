# G1-2 allocated-rectangle zero-base obstruction

Date: 2026-09-15

Status: **kernel-checked obstruction; G1-2 and G2-2 remain in progress.**

## Exact finite model

In `P2AllocatedRectangleZeroBaseObstruction.lean`, use the two open sources

```text
U0 = (-2, 2) x (-1, 1)
U1 = (-1, 1) x (-3, 3)
D1 = U1 \\ U0.
```

The compact literal zero-fibre core is
`[-1/2, 1/2] x {0}`, and the local physical rectangle is
`[-1/2, 1/2] x [-2, 2]`.  The core is compact, belongs to both sources, and
the whole local rectangle lies in `U1`.  Let `P = D1 intersection localRectangle`.

## Checked consequences

The proof establishes:

1. `P intersection zeroFibre = empty`.
2. `volume P > 0`, by containing `(-1/2, 1/2) x (1, 2)`.

Thus even a compact-core local-rectangle cover with source containment does
not imply that an allocated-rectangle piece has a nonempty, or ambient-a.e.
usable, own zero base.  It rules out the attempted inference from local
rectangle geometry plus least-index allocation intersection to an own-slice
charge.  It does not rule out a separately derived cross-cell redistribution,
relative coarea theorem, or a model-specific physical owner construction.

## Reproduction

From the Lake root:

```sh
lake build Research.NoiseSelectedRectification.P2AllocatedRectangleZeroBaseObstruction
lake env lean scripts/NSRTrustedBoundary.lean
```

The focused declarations report only `propext`, `Classical.choice`, and
`Quot.sound`.
