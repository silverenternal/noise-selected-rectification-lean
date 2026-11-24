# R7 critical manuscript escape-scale growth — evidence

**Artifact:** `R7CriticalManuscriptEscapeScaleGrowth20260924.lean`  
**Status:** `passed` as scale middleware.

`tendsto_criticalManuscriptEscapeScale_atTop` proves that any supplied
nonnegative critical-root sequence at natural cutoffs has
`log (1 + T n) → +∞`, and derives the same fact at `T (n + 1)`.  The proof composes the existing root-growth theorem,
order-preservation under addition by one, and `Real.tendsto_log_atTop`.

This is neither a root-existence/selection theorem nor an alignment of a
separate manuscript `A_n`.  It contains no posterior density, uniform-target,
`L¹`, setwise-TV, or Scheffé conclusion.  Focused build and trusted-boundary replay passed: 8,848 registered build
targets and 14,482 VPSP declarations, with only standard Lean foundations;
the trusted-boundary shell check and `git diff --check` also passed. Coverage
is 537 cited / 1,151 closure / 0 missing / 0 uncovered; snapshot
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_r7_scale_growth_succ.json`, SHA-256
`469eb94e6a3f0469de92ca4b049e9d5cc6fce7528143dd346365f97ea42fecef`.
