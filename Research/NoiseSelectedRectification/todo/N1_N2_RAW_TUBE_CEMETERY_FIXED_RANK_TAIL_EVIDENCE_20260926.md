# N1 physical cemetery: fixed-rank tail and full-evidence ratio (2026-09-26)

`N1N2RawTubeCemeteryFixedRankTail20260926.lean` applies the existing promoted-gap tail to the **single physical union** of all N1 raw cemetery chart images. `physicalUnion_rescaled_likelihood_tendsto_zero` proves, for every fixed `q : ℕ`,

```text
(∫ z in allRawCemeteryPhysicalPoints ε,
    residualGaussianLikelihood ε z ∂μ) / ε^q → 0
```

along `𝓝[>] 0`. The proof uses `allRawCemeteryPhysicalPoints_subset_gap` and the previously proved `P2N3UniformPriorMassEnvelope20260926.rescaled_setIntegral_residualGaussianLikelihood_tendsto_zero_uniform_prior` for the one promoted gap. A nonnegative set-integral comparison and squeeze transfer that limit to the physical union. Thus `q` may be the N3 evidence-floor rank even when individual N1 chart normal ranks differ.

`physicalUnion_fullEvidence_ratio_tendsto_zero` uses the concrete N3 floor producer `N3InteriorSelectedCellFullEvidenceFloor20260926.exists_fullEvidence_positive_floor_from_first_selectedCell`. Its selected interior zero point gives a positive eventual lower bound `c * ε^(normalRank x)` for **full** evidence. The general energy-gap posterior-tail theorem then controls the promoted gap, and the same nonnegative integral comparison controls the N1 physical union. The resulting numerator divided by `energyGapEvidence μ (residualEnergy data) ε` tends to zero. This is an actual full-evidence ratio, with no assumption that every N1 chart has the floor rank.

These limits concern one physical union. `N1N2RawTubeCemeteryOneTimePhysical20260926` supplies its measurable one-time partition under chart-image measurability. The local COV theorem can establish each chart-image measurability under its stated continuity/IFT premises. The limit theorems themselves use Lean's set integral, which is defined for arbitrary sets, and do not silently discharge those chart hypotheses. They also do not identify the sum of overlapping original raw-cell COV integrals with the physical union or control a sum of chart-dependent normalized raw masses.

Focused check from repository root:

```text
lake env lean Research/NoiseSelectedRectification/N1N2RawTubeCemeteryFixedRankTail20260926.lean
```

Passed. Both printed theorem audits list only `propext`, `Classical.choice`, and `Quot.sound`.
