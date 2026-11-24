# G2-2 affine selected-source fixed-local COV evidence (2026-09-24)

`G2_2AffineSelectedSourceFixedLocalCOV20260924.lean` proves two local atoms.

`IsCanonicalOwnedCOVCell.restrict_radius` restricts every field of the
canonical COV proposition from positive `r` to positive `r' ≤ r`; its
within-set derivative field uses `HasFDerivWithinAt.mono`.

`exists_affineSheet_selectedSource_fixedLocalCOVCell q R hR` returns `r, c`
with `0 < r ≤ R`, the full canonical COV certificate, and direct containment
of `Metric.ball q r` in the actual selected strict-IFT source.  It takes the
minimum of the cap, pointwise selected-source-ball radius, and canonical-cell
radius.

Replay:

```sh
lake build Research.NoiseSelectedRectification.G2_2AffineSelectedSourceFixedLocalCOV20260924
lake env lean scripts/NSRTrustedBoundary.lean
python3 scripts/NSRAuditCoverage.py --output Research/NoiseSelectedRectification/todo/NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_selected_source_fixed_local_cov.json
```

The focused registered build (8,748 targets), 14,497-declaration trusted
boundary replay, full shell check, coverage 538 cited / 1,154 closure / 0
missing / 0 uncovered, and `git diff --check` passed. Snapshot
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_selected_source_fixed_local_cov.json`,
SHA-256 `be0281e6b5cfa0cfcaff35839d35b93e55ee27f6d395ef8382f5a1deceee0afd`.
The declarations print only `propext`, `Classical.choice`, and `Quot.sound`.
No uniform nonescape, physical COV, coarea, tail, or posterior conclusion is
licensed.
