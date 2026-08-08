# O2.3: Tagged/cemetery target-space bridge

`P1StratifiedTaggedTopology.lean` gives the variable-codimension posterior
target a concrete metric-Borel interface.  For normal-coordinate chart spaces
`C i`, the target is the literal disjoint union

\[
  \{\dagger\}\;\sqcup\;\bigsqcup_{i\in\mathbb N} C_i
  \;=\; \Sigma_{k:\operatorname{Option}\,\mathbb N}
       \begin{cases}\mathrm{PUnit},&k=\mathrm{none},\\C_i,&k=\mathrm{some}\ i.\end{cases}
\]

The metric is `Metric.Sigma.metricSpace`: it preserves the chosen metric
inside each chart and separates different tags by at least one unit.  The
measurable structure is definitionally its metric Borel structure.  The
formal module proves:

- `tag_isometry`: each `C i → tagged` chart injection is an isometry;
- `tag_measurable`: with the metric Borel structures, each such injection is
  measurable; and
- `stratifiedTagged_polishSpace`: the tagged target is Polish provided the
  **selected** metric on every `C i` is nonempty, complete, and second
  countable.

The last condition deliberately concerns the exact chart metrics used by the
normal-coordinate law.  A bare assertion that a chart admits some compatible
Polish metric is not enough to certify the specific selected metric.

## Law-level use

The existing theorem
`boundedLipschitzConverges_of_singleIntegralStratifiedTubeUnion` in
`P1StratifiedTaggedPosteriorLaw.lean` can now be specialized with this target
after installing the explicit metric/Borel instances and building each
allocated chart map with `tag_measurable`.  Its summable tail budget comes from
the single-integral energy-atlas certificate, not from an assumed envelope.

## Boundary of this bridge

This file proves no coarea formula, normal-frame measurability, allocation
trace, cross-stratum incidence estimate, or posterior identity.  In
particular, it does **not** establish that an ambient point lying in multiple
tubes has the right tagged law.  Those are the remaining geometric inputs to
the existing BL-law reassembly theorem; this bridge only makes its target
space concrete and measurable once those inputs are supplied.
