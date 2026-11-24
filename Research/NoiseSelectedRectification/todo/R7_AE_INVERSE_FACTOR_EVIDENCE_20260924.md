# R7 a.e. inverse factorization — evidence

**Artifact:** `R7AEInverseFactor20260924.lean`  
**Scope:** R7 base square/sign reference only.

Kernel-checked declarations:

- `measurable_escapeBaseInverse`;
- `escapeBaseInverse_escapeBaseMap_squareSign`;
- `ae_escapeBaseInverse_and_positive`;
- `map_escapeBase_withDensity_of_measurable`;
- `escapeProjected_normalizedFullTagged_eq_escapeInverseDensity`.

The final theorem gives the exact measure equality for every *measurable*
`w : ℝ × ℝ → ENNReal`:
\[
 (escapeBaseMap_A)_\#(\mu_{sqsign}[w])
 = (escapePositiveReference[escapeSquareLogDensity_A])[\widetilde w].
\]
The only discarded source point is `x=0`, certified null by
`Real.volume_singleton`; no other branch or fibre is silently removed.

`#print axioms` reports only Lean's standard `propext`, `Classical.choice`,
and `Quot.sound` for all listed declarations.

The final declarations establish both literal **D** and literal tagged-reference
**Q** normal-marginal escape-coordinate representations, after proving the
relevant measurability.  They do not yet compose Q with the physical
selected-head candidate under its positive-mass premise, establish a D-versus-Q
escape `L¹` equality, posterior convergence, conventional TV, or Scheffé.

Fresh registered validation after the Q theorem passed:

- `lake build Research.NoiseSelectedRectification.R7AEInverseFactor20260924` —
  8,843 jobs;
- `lake env lean scripts/NSRTrustedBoundary.lean` — 14,448 VPSP declarations;
- `bash scripts/check_nsr_trusted_boundary.sh` — passed;
- coverage — 537 cited / 1,143 import closure / 0 missing / 0 uncovered;
- snapshot `NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_r7_ae_inverse_q.json`, SHA-256
  `4f3940b67c76a8004451c990922eb1988a20ccab0deb3886466efbcb0efb54cb`;
- `git diff --check` — passed.
