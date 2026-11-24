# N6 intrinsic/R2/R4/R5 status check (2026-09-14)

The current `G2_FULL_RECTANGLE_MODULES_20260913.json` manifest has 76 entries.
Each registered R1-S, R2 beta-log-tail, R4, R5, and G2 physical-charge module occurs as a Lake root, as an import in
`scripts/NSRTrustedBoundary.lean`, and as a required theorem guard there.

Reproducible checks from the repository root:

```text
lake build FlowAArchitectureProofs
lake env lean scripts/NSRTrustedBoundary.lean
python3 scripts/NSRAuditCoverage.py --output \
  Research/NoiseSelectedRectification/todo/N6_INTRINSIC_R2_COVERAGE_SNAPSHOT_20260914.json
git diff --check
```

Results: the Lake build completed 9263 jobs; the transitive trusted boundary
checked 11152 `VPSP` declarations; the current coverage replay found 135 cited Lean sources and
578 local sources in import closure, with zero missing and zero uncovered.
The audit accepts only `propext`, `Classical.choice`, and `Quot.sound`.

Parent status is unchanged: `N0`, `N4`, and `N5` are completed; `N1` and
`N2` are in progress; `N3` and `N6` are pending. R1-S now proves the actual
fixed-prior selected-atom posterior mass tends to one: the baseline, early
prefix, and reindexed later tail have all been absorbed into the exact
raw-evidence remainder bound. This construction uses a continuous-plus-Dirac
prior and is outside Gaussian compatibility. R4 now proves a model-specific
selection law: for `x^2*(x-1)^4` under a fixed standard Gaussian prior, the
literal quartic cutoff evidence divided by total evidence tends to one. This
does not provide a general multi-contact classification or an NSR-S theorem.
R2 now has the conditional lower-power Gaussian-evidence transfer, a
finite-noise sandwich, and a completed same-witness local chain: one nonlinear
moving product slab has actual Gaussian evidence at least
`c * epsilon^normalRank`, lies in a literal `Lres * epsilon` residual
sublevel, and therefore yields an actual prior/sublevel-mass lower bound of
the same rank power. Uniform cell families, global allocation, matching upper
bounds, and an NSR-S posterior theorem remain unproved. The periodic G2
additions establish exact root
translation/reflection conjugacy, residual-energy invariance, a trivial
rank-selected tangent kernel, a germ-local inverse transport, a conditional
common-radius physical transport theorem, and exact norm preservation of
`Q_n` (including preservation of zero-centred closed balls). They do not
establish a uniform coordinate radius because the remaining germ statement
has only `forall n, exists delta_n`. Canonical Borel subcells now have Borel
normal/tangent sections, an exact base-normal fibre witness, and raw-product
Fubini under an explicit integrability hypothesis. Nonlinear COV-weight
integrability, normal-tube control, relative coarea, and the same-cell
allocated slice-charge comparison remain absent. The G2 local physical-charge
estimate and periodic coexistence package do not provide a global
cell-to-charge redistribution. R5 remains a P1 boundary model rather than an
NSR-S counterexample.

The R2 local statement is now exposed directly by
`R2CleanStratumLocalSublevelPower.lean`: each fixed clean-stratum point has
local constants giving an actual ambient-prior residual-sublevel lower bound
`c * epsilon^normalRank`. This is a local sufficient condition only. The
separately checked explicit noncompact model
`R2NoncompactBetaPhaseAlgebra.lean` records its threshold algebra, while
`R2_NONCOMPACT_BETA_PHASE_EVIDENCE_20260914.md` supplies conventional proofs
of the three evidence regimes for `F_beta(x,y)=exp(-beta*x^2)*y`. Neither
item is registered here as a general NSR-S result or a priority claim; the
primary-source gate in the one-week sprint remains open.

`R2BetaLogTailLeanAtoms.lean` is now also registered in Lake, the trusted
boundary, and the coverage manifest. It checks only exact alpha-regime,
cutoff-equation, and exponent/constant identities for the R7 logarithmic-tail
family. It does not formalize integrals, cutoff existence, asymptotics,
total-variation convergence, or priority.

The coalescing-contact proof draft now has a registered formal calibration:
`R4CoalescingContactLeanAtoms.lean` checks the critical-scale power identity,
the two local-width identities, and the `(2,4)` specialization. It is a
trusted exact-algebra component only; no integral asymptotic, TV limit, T3,
or priority conclusion is promoted by that registration.
