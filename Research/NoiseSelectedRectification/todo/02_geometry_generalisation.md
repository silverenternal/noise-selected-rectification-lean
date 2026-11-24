# Phase 2 — static geometric generalisation

## Target

Seek the smallest extension of the submitted (F_g) theorem that keeps a
literal residual-side hypothesis and derives, rather than assumes, physical
allocation, normal Jacobian factors, evidence scale, and global tightness.

The preferred first target is a finite-dimensional residual with finitely many
noncompact clean strata and a countable isolated family. Variable codimension
is allowed only when the normal-volume comparison is explicit.

## Work packages

- prove a reusable nonlinear fixed-slice area/coarea lemma;
- derive a common physical allocation from the residual, not from a supplied
  atlas;
- derive one global tail budget from profile/prior data;
- prove the normalized ambient posterior limit and a sharp failure example;
- formalize only the algebraic and measure identities that support the theorem.

## Acceptance gate G2

All of the following must hold:

- a complete theorem statement is written before new Lean declarations;
- every chart radius, remainder, and summability bound is derived from the
  declared residual/prior fields;
- scalar evidence and bounded-test numerator use the same physical cells;
- the proof includes a non-tight counterexample when the global condition is
  removed;
- the result survives the G1 comparator audit.

Otherwise retain the current JMAA theorem as the endpoint and do not advertise
a general stratified theorem.

## 2026-09-26 checkpoint: fixed slice versus finite noise

The generic nonlinear Hausdorff area formula and weighted pushforward for
each **actual selected zero-normal section** are Lean-checked. Under an
explicit uniform F-side derivative bound, common tangent dimension, finite
owner `G_q` budget, and canonical nonescape, the same allocation also has a
finite Gaussian-weighted zero-section tail; see
`N1_N2_FSIDE_DERIVATIVE_WEIGHTED_ZERO_SECTION_TAIL_EVIDENCE_20260926.md`.

This completes the intrinsic fixed-slice area portion of the first work
package under its stated allocation premise. A later Lean theorem also
derives a per-cell separable normal × tangent Gaussian inverse-COV bound on
every full off-fibre promoted image. G2 remains open because its explicit
centre/determinant coefficients have no proved **countable same-allocation
physical budget** or intrinsic `G_q` comparison, and the unrestricted
posterior assembly is incomplete.
