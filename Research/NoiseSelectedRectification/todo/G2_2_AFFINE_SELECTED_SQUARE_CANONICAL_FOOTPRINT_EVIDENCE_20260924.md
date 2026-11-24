# G2-2 affine selected-square canonical-footprint evidence (2026-09-24)

Artifact: `G2_2AffineSelectedSquareCanonicalFootprint20260924.lean`, theorem `exists_affineSelected_square_canonicalFootprint_preimage`.

Focused registered build passed:

```sh
cd /home/hugo/codes/noise-selected-rectification-lean
lake build Research.NoiseSelectedRectification.G2_2AffineSelectedSquareCanonicalFootprint20260924
```

It completed 8,843 build jobs on 2026-09-24. `#print axioms` reports only `propext`, `Classical.choice`, and `Quot.sound`. Full trusted-boundary replay remains a separate required evidence step.

## Registered trust and coverage replay

After adding the module to `lakefile.lean` and `scripts/NSRTrustedBoundary.lean`, the following passed on 2026-09-24:

```sh
lake env lean scripts/NSRTrustedBoundary.lean
bash scripts/check_nsr_trusted_boundary.sh
python3 scripts/NSRAuditCoverage.py --output \
  Research/NoiseSelectedRectification/todo/NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_g2_selected_square_canonical_footprint.json
git diff --check
```

The transitive trusted boundary checked 14,645 declarations. The trust script
reported no `sorry`, custom axiom, or `opaque` source. Coverage was 547 cited
sources / 1,190 import-closure sources / 0 missing / 0 uncovered.
