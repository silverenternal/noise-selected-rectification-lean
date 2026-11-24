# N1 atom evidence — fixed-slice compact/Borel image

Date: 2026-09-12

The new atom is `P2N1FixedSliceCompactBorelAtom.lean`.  It contains no
research-level assumptions: for finite-dimensional real normed spaces and a
continuous map `f`, it proves that `f '' closedBall c r` is compact and
Borel, with a positive-radius corollary.  This is the topological domain/image
input for a later injective fixed-slice area-formula application.

Targeted verification command:

```text
lake env lean Research/NoiseSelectedRectification/P2N1FixedSliceCompactBorelAtom.lean
```

Current result: **passed locally**.  The command exited 0 after the required
dependency became available.  Lean emitted only unused-variable linter
warnings.  The generated `#print axioms` output for both declarations was
`[propext, Classical.choice, Quot.sound]`; no `sorryAx` occurred.

The atom deliberately does not state injectivity, a Hausdorff-area identity,
coarea, or a reciprocal normal-Gram formula.
