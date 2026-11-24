# N1 cross-indexed allocation-multiplicity obstruction evidence (2026-09-24)

## Lean atom

`N1CrossIndexedMultiplicityObstruction20260924.lean` proves three facts for a
minimal nonnegative double-indexed family:

1. `canonicalCharge k = if k = 0 then 1 else 0` is summable;
2. `crossIndexedCharge (i, k) = canonicalCharge k` is bounded by the retained
   child charge for every `(i,k)`; and
3. `crossIndexedCharge` is not summable on `ℕ × ℕ`.

For (3), summability would restrict along the injective map
`i ↦ (i,0)` to summability of the constant real sequence `1`; its required
limit at infinity would force `1 = 0`.

## Semantic audit

This exactly isolates the remaining allocation-accounting premise after
`N1AffineCrossIndexedSliceCharge20260924`: its local inequality has a retained
anchored index `i` and canonical index `k`, whereas
`sliceCharge` summability controls only `k`.  Thus a summation over anchored
cells cannot use the existing child budget unless it additionally proves a
summable incidence/multiplicity control or a one-time pairwise-disjoint
ambient/source reassembly.

The countermodel is abstract.  It does not instantiate an NSR-S fibre, refute
a strengthened NSR-S premise, derive an ambient normal-tube bound, establish
global coarea, or imply a posterior/tail result.

## Registration and replay

The module is registered in `lakefile.lean` and
`scripts/NSRTrustedBoundary.lean`.

```sh
lake build Research.NoiseSelectedRectification.N1CrossIndexedMultiplicityObstruction20260924
lake env lean scripts/NSRTrustedBoundary.lean
bash scripts/check_nsr_trusted_boundary.sh
python3 scripts/NSRAuditCoverage.py \
  --output Research/NoiseSelectedRectification/todo/NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_n1_cross_indexed_multiplicity.json
git diff --check
```

All commands passed.  The focused registered build completed 8,655 jobs; the
registered-tree replay `lake build FlowAArchitectureProofs` completed 9,801
jobs.  The trusted-boundary replay checked 14,481 `VPSP` declarations; the
atom's printed axiom closure and the global trust audit contain only `propext`,
`Classical.choice`, and `Quot.sound`.  The coverage snapshot records 537 cited
sources / 1,151 import-closure sources / 0 missing / 0 uncovered, SHA-256
`30c731307107fa24e1c767110f9d39f3fadbdebe833e0187e89118b94e3ab13b`.
