# R7 branchwise square-to-escape coordinate evidence — 2026-09-24

## Blueprint

After normal-coordinate marginalization, the next interface is the scalar map

```text
e_A(t) = log(1+t)/A,       t > -1,
```

on each real-sign branch of the already established square-coordinate
transport.  The planned conclusion is a density identity relative to
`Bool-count × Lebesgue`.  Before attempting that global conclusion, the
required atomic checks are: coordinate inverse, derivative/Jacobian, an exact
finite-window transport from the existing square Jacobian reference, and an
explicit zero-fibre audit.

## Registered facts

`R7EscapeBranchJacobian20260924.lean` proves:

- `unescapeScalar A y = exp(A*y)-1` and `escapeScalar A t = log(1+t)/A` are
  inverse on `A ≠ 0`, `t > -1`;
- their pointwise derivatives are respectively
  `(1+t)⁻¹/A` and `A * exp(A*y)`;
- `escapeScalar A t = 0 ↔ t = 0` on the natural domain;
- on every existing finite square window `Icc a b`, `0 < a ≤ b`, the actual
  positive and negative source measures, after `squareSignMap` and
  `escapeBaseMap`, equal the corresponding `true` and `false` escape-branch
  pushforwards of the **existing** Jacobian-weighted `target (Icc a b)`;
- the positive branch's zero escape fibre is set-theoretically empty on such
  separated windows; without separation, the literal square-source zero
  fibre is exactly `{0}`, and its image has zero mass under the actual
  `r7TaggedSquareSignReference`.

The two finite transport theorems are exact `Measure.map` equalities.  They
reuse `map_squareSign_source_Icc` and
`map_squareSign_sourceNeg_Icc`, then only `Measure.map_map` and the proved
sign-tag identities.  They do not assume a new analytic CoV theorem.

## Boundary

No theorem in this atom identifies the post-log pushforward of
`target (Icc a b)` with `escapeReference.withDensity _`.  In particular, it
has **not** proved the global unbounded log change-of-variables, the resulting
scale/Jacobian density, any `count × volume` reference identity, or a
conventional escape-coordinate TV/`L¹` statement.

The next hard obligation is an actual measure-level log substitution for the
Jacobian-weighted square reference, first on finite windows and then under a
separately justified exhaustion.  Its density must retain the `A` factor and
must use the normal marginal supplied by
`R7EscapeNormalMarginalFubini20260924`; it cannot be inferred from the
pointwise derivative alone.

## Replay

```sh
lake env lean Research/NoiseSelectedRectification/R7EscapeBranchJacobian20260924.lean
```

Focused replay completed on 2026-09-24.  Printed exported axioms contain only
`propext`, `Classical.choice`, and `Quot.sound`; there is no `sorryAx`, custom
axiom, or opaque proof source.
