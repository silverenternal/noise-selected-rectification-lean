# G2-2 interior canonical-child alignment audit (2026-09-23)

## Atomic result

`G2_2InteriorCanonicalChildTangentBallCharge20260923.lean` proves
`exists_interiorCanonicalChild_tangentBall_positive_sliceCharge`.

At an owned clean-stratum zero-fibre anchor `x`, fix canonical index `k`.
If the literal set

```lean
nearLevelCanonicalAllocatedCell ... k ∈ 𝓝 x
```

then it contains a metric ball about `x`.  The already verified local inverse
chart puts a positive-radius tangent ball into that ambient ball and the exact
zero fibre.  Therefore its actual-slice image lies in the same canonical
allocated child.  With the following explicit analytic inputs:

- a positive `G_q` lower bound on that child's zero slice;
- a positive normal-Gram lower bound on the tangent ball;
- measurability and the exact normal-Gram Hausdorff area formula;
- equality between the child stratum dimension and the tangent-kernel
  dimension;

the theorem proves both the numerical lower bound
`cG * H^n(B) ≤ sliceCharge ... k` and strict positivity of that one
`sliceCharge`.

Under the interior premise, this route does not require a separate equality
between a preselected refined cell and the canonical slice.  Its interior and
child-wide density premises are additional conditions, so it is not an
unconditional strengthening of that earlier interface.

## What it does not prove

The NSR-S allocation object supplies measurable, pairwise-disjoint
least-index cells.  It does **not** state that the owner of a point contains a
neighbourhood of that point.  Hence `hinterior` is an added condition, not an
instantiated NSR-S fact.  The density-floor premise is likewise not derived:
the current derived floor is only relative to a fixed-rank locus.

## Kernel-checked countermodel boundary

The same Lean file proves
`no_positive_ball_subset_singleton_at_zero`:

```lean
¬ ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : ℝ) r ⊆ ({0} : Set ℝ)
```

The checked theorem is the geometric no-ball fact.  A singleton can be used
as a Borel cell of a measurable partition while owning its anchor and having
no ambient interior there.  Thus measurability, membership/ownership,
countability, and disjointness alone cannot imply the interior premise.  This does not model every NSR-S field; it
is the exact missing set-theoretic implication needed by the proposed
upgrade.

## Verification

Focused command, from repository root:

```sh
lake env lean \
  Research/NoiseSelectedRectification/G2_2InteriorCanonicalChildTangentBallCharge20260923.lean
```

It passes and reports only Lean's standard trusted axioms
`propext`, `Classical.choice`, and `Quot.sound` for the main theorem.  The module is registered in the focused Lake target and trusted-boundary import list; no global architecture replay is claimed.
