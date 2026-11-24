# G2-2 allocation-to-budget bridge blueprint (2026-09-13)

Goal: connect each existing `nearLevelCanonicalAllocatedCell` to the proved
rescaled small-radius integral budget.  The bridge must expose, as explicit
hypotheses, the physical-cell localization and the intrinsic pointwise
comparison; the owner label alone does not imply either estimate.

Deliverable: a conditional Lean theorem, uniform in the allocation index `n`,
whose conclusion bounds the integral over the actual allocated cell by the
rescaled intrinsic budget.  Failure to provide localization or comparison is a
geometric blocker and must not be hidden in the API.
