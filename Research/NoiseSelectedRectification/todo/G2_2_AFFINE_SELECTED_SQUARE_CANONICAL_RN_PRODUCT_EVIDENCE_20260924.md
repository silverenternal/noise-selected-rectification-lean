# G2-2 affine selected-square canonical RN/product evidence (2026-09-24)

Artifact: `G2_2AffineSelectedSquareCanonicalRNProduct20260924.lean`.

Registered theorem:
`exists_affineSelected_square_canonical_weightedProductTransport`.

Focused build passed:

```sh
cd /home/hugo/codes/noise-selected-rectification-lean
lake build Research.NoiseSelectedRectification.G2_2AffineSelectedSquareCanonicalRNProduct20260924
```

The theorem has only Lean's standard trusted axioms (`propext`,
`Classical.choice`, `Quot.sound`), as checked by its terminal `#print axioms`.
The source is registered in `lakefile.lean` and
`scripts/NSRTrustedBoundary.lean`. Full trusted-boundary, source-trust,
coverage, and diff checks are recorded after their completed commands.

## Registered replay

After registration, all required checks passed on 2026-09-24:

```sh
lake env lean scripts/NSRTrustedBoundary.lean
bash scripts/check_nsr_trusted_boundary.sh
python3 scripts/NSRAuditCoverage.py --output \
  Research/NoiseSelectedRectification/todo/NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_g2_selected_square_canonical_rn_product.json
git diff --check
```

The trusted boundary checked **14,650** VPSP declarations. The trust script
found no `sorry`, custom axiom, or `opaque` source. Coverage was **548 cited**
Lean sources / **1,192 closure** sources / **0 missing** / **0 uncovered**.
Snapshot SHA-256:
`eb162d384d4f6dfa44f11b670c9d430cd96948172eb8026499f98c6ac555c557`.
