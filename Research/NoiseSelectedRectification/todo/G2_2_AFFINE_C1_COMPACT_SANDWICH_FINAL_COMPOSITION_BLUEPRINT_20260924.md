# Affine C1 compact-sandwich final composition blueprint (2026-09-24)

## Goal

Starting from one invocation of
`exists_halfRadius_compactSandwich`, retain its literal refined cell `Q'` and
its literal compact coordinate hull `S.K`.  On that same witness:

1. derive a finite bound `H` for the live selected-inverse determinant on the
   exact aligned normal/base cylinder;
2. discharge physical integrability, coordinate integrability, coordinate-cell
   measurability, and global live product-density measurability;
3. apply the direct determinant Gaussian normal-tube consumer and return a
   finite normal constant multiplying the canonical slice charge.

## Proof atoms

### Compact determinant middleware

Let `e` be the derivative equivalence stored by the literal cell `Q`.  Map the
given compact coordinate sandwich to

`Kdet = e.symm '' S.K`.

This is compact.  For `w = e.symm y` with `y in S.K`, the inclusion
`S.K subset inverseBall` supplies the stored `ContDiffAt` fact for the literal
local inverse at `y`; composition with `e` supplies `ContDiffAt` for the exact
map whose `fderiv` occurs in the live determinant.  Its absolute determinant
is therefore continuous on `Kdet`, so compactness gives a real bound and
`ENNReal.ofReal (max B 0)` gives a finite `H`.

For a point in the exact aligned normal/base cylinder, rectangular mixing and
the canonical coordinate-subcell bridge put its `WithLp.toLp` coordinate in
the selected-chart image of `Q.P.cell`.  The sandwich then places that same
coordinate in `S.K`, hence its `e.symm` image in `Kdet`.  This proves the bound
without constructing or identifying any further refinement.

### Final composition

Invoke `exists_halfRadius_compactSandwich` exactly once.  Use its `S` for both
the determinant middleware and coordinate integrability.  Obtain physical
integrability and coordinate-cell measurability directly from the C1-aligned
integrability middleware, and product-density measurability from the global
live-density theorem.  Apply the direct determinant normal-tube theorem and
return its explicit finite constant.

## Literal-object audit requirements

- one existential refinement invocation only;
- the same literal `Q'`, `Q'.P.cell`, centre, selected chart, local inverse,
  derivative equivalence, determinant, prior, epsilon and `S.K` throughout;
- no equality between independently existentially produced refinements;
- no raw/global inverse or synthetic determinant substitution.

## Validation

- focused Lean replay;
- `#print axioms` for both exported theorems;
- word-boundary scan for placeholder proof commands;
- `git diff --check`.
