# N1 affine dependent-Sigma common target evidence (2026-09-24)

`N1AffineDependentSigmaCommonTarget20260924.lean` embeds each literal
`AffineAlignedSelectedProductSpace (P i)` into the common dependent sum
`Sigma fun i => AffineAlignedSelectedProductSpace (P i)`.  The embeddings,
composed local maps and tag fibres are measurable; pushed live measures are
supported on pairwise-disjoint tag fibres; local COV transports through the
embedding; and the final theorem calls the registered piecewise normalized
COV package.

Status: `passed_scoped; registered`.  Focused replay passed with only
`propext`, `Classical.choice`, and `Quot.sound`.  The registered build
completed 10,022 jobs and the trusted boundary checked 16,716 declarations.
Concrete instantiation still needs the pair-indexed source cells, their local
COV/support data, one positive component, finite `tsum`, and a measurable
fallback.
