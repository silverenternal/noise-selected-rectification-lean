# Evidence — R4 all-separation kernel ratio

Target modules: `R4PositiveSeparationUniformRatio20260924.lean` and
`R4AllSeparationUniformRatio20260924.lean`.

Focused Lean elaboration has checked the positive two-case assembly and the
all-real ratio assembly, with printed axiom sets restricted to
`propext`, `Classical.choice`, and `Quot.sound`.  The global positivity and unnormalised display-shaped corollary are now registered. `lake build Research.NoiseSelectedRectification.R4AllSeparationUniformRatio20260924` completed 8,691 jobs. The full source trust script passed with no `sorry`, custom axiom, or opaque source; the direct trusted replay checked 15,001 `VPSP` declarations. Coverage is 565 cited / 1,242 closure sources / 0 missing / 0 uncovered in `NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_r4_all_separation_uniform_ratio.json`; `git diff --check` passed.
