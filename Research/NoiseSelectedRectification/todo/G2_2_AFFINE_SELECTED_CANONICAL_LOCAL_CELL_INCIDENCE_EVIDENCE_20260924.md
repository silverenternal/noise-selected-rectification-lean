# G2-2 affine selected-square/canonical-local-cell incidence evidence (2026-09-24)

## Kernel-checked artifact

`G2_2AffineSelectedCanonicalLocalCellIncidence20260924.lean` registers:

```lean
exists_affineSelected_coordinateSquare_in_canonicalLocalCOVSource
```

It returns the common local COV certificate and a positive coordinate square,
with separate literal containment proofs into the canonical local source and
the actual strict-IFT selected source.

## Focused verification

```sh
cd /home/hugo/codes/noise-selected-rectification-lean
lake env lean Research/NoiseSelectedRectification/G2_2AffineSelectedCanonicalLocalCellIncidence20260924.lean
```

This command passed on 2026-09-24. `#print axioms` reports only `propext`,
`Classical.choice`, and `Quot.sound`, with no `sorryAx`. The module is
registered in `lakefile.lean` and `scripts/NSRTrustedBoundary.lean`.

## Claim boundary

The focused check does not establish a registered-tree replay. It proves no
canonical derivative-coordinate footprint, product-measure transport,
live-density equality, allocation, `sliceCharge`, tail, coarea, posterior,
PDE, or OU conclusion.

## Registered-tree replay

The module was registered in both `lakefile.lean` and
`scripts/NSRTrustedBoundary.lean`. On 2026-09-24:

```sh
lake build FlowAArchitectureProofs
lake env lean scripts/NSRTrustedBoundary.lean
bash scripts/check_nsr_trusted_boundary.sh
python3 scripts/NSRAuditCoverage.py --output \
  Research/NoiseSelectedRectification/todo/NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_g2_selected_canonical_local_incidence.json
git diff --check
```

passed. The registered build checked 9,836 jobs; the transitive trusted
boundary checked 14,636 `VPSP` declarations; coverage was 546 cited / 1,186
closure / 0 missing / 0 uncovered. The coverage snapshot SHA-256 is
`570589ce4950fad2c2497221b2e7217a5f35e47382e94b66d633221c867ff7f3`.
