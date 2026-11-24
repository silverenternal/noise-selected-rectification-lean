# R7 full-posterior escape reference density — evidence

**Artifact:** `R7FullPosteriorEscapeReferenceDensity20260924.lean`  
**Status:** passed as a full-`D` reference-normalization atom.

The exported theorem proves the literal physical posterior's escape projection
equals `escapePositiveReference.withDensity (fullEscapeReferenceDensity L beta A)`
for every `A > 0`. The density is exactly the square/log Jacobian multiplied
by `taggedNormalMarginal (D L beta)` after the checked escape inverse. No
selected candidate `Q` occurs in either definition or proof.

The companion audit records why this cannot yet be rewritten as manuscript
equation (17): the normal integral has not been evaluated, the physical and
manuscript normalizers have not been identified, and the sign/support target
has not been normalized to the unit interval. Thus no pointwise/AE `q_L`
identity, `L¹` convergence, Scheffé result, or conventional TV claim follows.

## Registration and replay

From the repository root, all commands passed on 2026-09-24:

```sh
lake env lean Research/NoiseSelectedRectification/R7FullPosteriorEscapeReferenceDensity20260924.lean
lake build Research.NoiseSelectedRectification.R7FullPosteriorEscapeReferenceDensity20260924
scripts/check_nsr_trusted_boundary.sh
python3 scripts/NSRAuditCoverage.py --output Research/NoiseSelectedRectification/todo/NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_r7_full_posterior_escape_reference_density.json
sha256sum Research/NoiseSelectedRectification/todo/NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_r7_full_posterior_escape_reference_density.json
git diff --check
```

The registered-tree build completed **8,849** jobs. The trusted-boundary scan
checked **14,516** `VPSP` declarations and reported only `propext`,
`Classical.choice`, and `Quot.sound`. Coverage recorded **542** citations,
**541** unique cited Lean sources, **1,160** local sources in import closure,
and **0** missing or uncovered sources. Snapshot SHA-256:
`51cf7a064ac5a8cc051b6959576da822fcd295f88d8cae255665e8dca3e8fa96`.
