# G1-2 intrinsic `G_q` comparison blocker (2026-09-12)

## Current decision

G1-2 remains `in_progress`. A new kernel-checked comparison in
`P2BareCellEnvelope.lean` settles one interpretation: existence of an
**unrestricted** summable measurable envelope on a countable measurable
partition is equivalent to finite intrinsic mass on the covered domain.
See `todo/G1_BARE_CELL_ENVELOPE_EVIDENCE_20260912.md`.

Thus the bare-envelope strict-separation route is **failed**. No example
can separate these equivalent predicates. This does not establish equivalence
with a prescribed physical chart majorant, and does not trigger retirement of
the full NSR-S target without that additional comparison.

## Evidence and limitations

- The periodic witness proves finite literal intrinsic `G_q` mass (`ne_top`
  means not infinite, not nonzero).
- The escaping witness proves a local-regularity-only failure and posterior
  non-tightness. It is not a strict separation theorem for all atlas conditions.
- The new bare-envelope equivalence uses an explicit cover. An estimate on
  a union of cells is a global estimate only after this union is identified
  with the intended domain (or after the uncovered part is controlled).
- For pairwise disjoint cells, grouping integrals by owner does not need an
  additional chart-overlap constant.

## Correction to the earlier rescaling attempt

The earlier claims about multiplying arbitrary masses by `2^n` or `2^-n`
were too strong. For example, positive masses `4^-n` stay summable after
multiplication by `2^n`; a divergent sequence `4^n` stays divergent after
multiplication by `2^-n`.

For nonnegative finite masses, `a_n = m_n + 1` is always a divergent
upper bound on infinitely many indexed cells. This is a **bad choice** of
envelope and cannot disprove existence of a good summable envelope. The
bounded undercount `b_n = 2^-n * m_n / (1 + m_n)` has finite sum, but is not
a dominating majorant in general. Neither construction separates the
predicates needed by NSR-S.

## Remaining mathematical interface

Fix the geometrically prescribed majorant before attempting strict separation:

1. actual chart family and full physical allocation/coverage;
2. exact Jacobian, prior-density and likelihood comparison on those cells;
3. common small-noise scaling, constants, and quantifiers over all cells;
4. relation of that specific bound to the literal F-derived `G_q` field.

The new `HasSummableCellEnvelope` deliberately contains none of these
finite-noise geometry requirements. It must not be substituted for this
remaining interface or inserted into the F-side skeleton as an assumption.
The source-based subsumption and NSR-S retirement gates remain in
`P2_N0_COMPARATOR_MATRIX.md` and `P2_INDEPENDENT_CLAIM.md`.
