import Research.NoiseSelectedRectification.P1CountablePosteriorLaw

/-!
# Geometric total-variation selection for P1

`P1IntrinsicTubeBudget` derives a summable branch envelope from factorwise
geometry, while `P1CountablePosteriorLaw` upgrades a Tannery envelope to a
law-level statement.  This module composes the two without treating either
the summability or the posterior-law conclusion as primitive.

The result is deliberately a theorem about the localized, normalized branch
law.  Constructing the required normal charts and proving that these localized
branches exhaust an actual nonlinear posterior remain separate analytic
obligations; this file does not relabel them as solved.
-/

namespace VPSP.P1GeometricPosteriorLaw

open Filter Topology MeasureTheory
open VPSP.CleanStratumGaussianLocalization
open VPSP.CountableStratifiedGaussianPosteriorSelection
open VPSP.P1IntrinsicTubeBudget
open VPSP.P1CountablePosteriorLaw

noncomputable section

variable {X : Type*} [MeasurableSpace X]
variable {mu : Measure X}

/-- **Factorwise geometry controls the whole normalized branch law.**  A
Gaussian tube certificate is first converted into the summable envelope of
the actual localized contributions; the countable Tannery argument then gives
total-variation convergence to the minimum-codimension mixture.  The theorem
is strictly stronger than coordinatewise posterior-weight convergence. -/
theorem localizedPosterior_totalVariation_tendsto_of_gaussianTubeCertificate
    (family : IntrinsicCleanChartFamily mu) (geometry : GaussianTubeGeometry)
    (certificate : GaussianTubeCertificate family geometry) :
    Tendsto
      (fun epsilon : ℝ => branchTotalVariation
        (posteriorWeight
          (localizedContribution
            (family.toCountableCleanChartFamily geometry certificate)) epsilon)
        (selectedWeight
          (toCountableStratifiedData
            (family.toCountableCleanChartFamily geometry certificate))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let chartFamily := family.toCountableCleanChartFamily geometry certificate
  exact posteriorWeight_totalVariation_tendsto_zero_of_tannery
    (toCountableStratifiedData chartFamily)
    (localizedContribution chartFamily)
    (chartEnvelopeMass chartFamily)
    chartFamily.envelopeMass_summable
    (by
      intro i
      simpa [chartFamily, tanneryBranchLimit, toCountableStratifiedData] using
        (localizedContribution_tendsto chartFamily i))
    (eventually_localizedContribution_le_chartEnvelopeMass chartFamily)

/-- The total-variation statement above is a statement about genuine branch
probability masses: at every sufficiently small positive noise level, every
localized posterior weight is nonnegative and the countable total is one.
The eventual denominator positivity is derived from the same geometric
summable envelope, not inserted as a separate normalization assumption. -/
theorem eventually_localizedPosterior_isProbability_of_gaussianTubeCertificate
    (family : IntrinsicCleanChartFamily mu) (geometry : GaussianTubeGeometry)
    (certificate : GaussianTubeCertificate family geometry) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∀ i, 0 ≤ posteriorWeight
        (localizedContribution
          (family.toCountableCleanChartFamily geometry certificate)) epsilon i) ∧
      (∑' i, posteriorWeight
        (localizedContribution
          (family.toCountableCleanChartFamily geometry certificate)) epsilon i) = 1 := by
  let chartFamily := family.toCountableCleanChartFamily geometry certificate
  let data := toCountableStratifiedData chartFamily
  have htotal : Tendsto
      (fun epsilon : ℝ => ∑' i, localizedContribution chartFamily epsilon i)
      (𝓝[>] (0 : ℝ)) (𝓝 (leadingCoefficient data)) := by
    simpa [data, chartFamily, leadingCoefficient, tanneryBranchLimit,
      toCountableStratifiedData] using
      (tendsto_tsum_of_dominated_convergence chartFamily.envelopeMass_summable
        (fun i => localizedContribution_tendsto chartFamily i)
        (eventually_localizedContribution_le_chartEnvelopeMass chartFamily))
  have hleading : 0 < leadingCoefficient data := leadingCoefficient_pos data
  have hden : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      0 < ∑' i, localizedContribution chartFamily epsilon i :=
    (tendsto_order.mp htotal).1 _ (by linarith)
  filter_upwards [hden, self_mem_nhdsWithin] with epsilon hdenominator hepsilon
  constructor
  · intro i
    unfold posteriorWeight
    exact div_nonneg
      (localizedContribution_nonneg family geometry certificate hepsilon.le i)
      hdenominator.le
  · rw [show (fun i => posteriorWeight (localizedContribution chartFamily) epsilon i) =
      fun i => localizedContribution chartFamily epsilon i /
        ∑' j, localizedContribution chartFamily epsilon j by rfl]
    rw [tsum_div_const]
    exact div_self (ne_of_gt hdenominator)

/-- The factorwise uniform tube regime is enough to derive the same
law-level selection once its local chart-envelope estimate is available. -/
theorem localizedPosterior_totalVariation_tendsto_of_uniformTubeGeometryRegime
    (family : IntrinsicCleanChartFamily mu) (geometry : GaussianTubeGeometry)
    (chart_envelope_le_budget : ∀ i,
      P1IntrinsicTubeBudget.chartEnvelopeMass family i ≤ gaussianTubeBudget geometry i)
    (regime : UniformTubeGeometryRegime geometry) :
    Tendsto
      (fun epsilon : ℝ => branchTotalVariation
        (posteriorWeight
          (localizedContribution
            (family.toCountableCleanChartFamily geometry
              (GaussianTubeCertificate.ofUniformTubeGeometryRegime family geometry
                chart_envelope_le_budget regime))) epsilon)
        (selectedWeight
          (toCountableStratifiedData
            (family.toCountableCleanChartFamily geometry
              (GaussianTubeCertificate.ofUniformTubeGeometryRegime family geometry
                chart_envelope_le_budget regime)))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  exact localizedPosterior_totalVariation_tendsto_of_gaussianTubeCertificate
    family geometry
    (GaussianTubeCertificate.ofUniformTubeGeometryRegime family geometry
      chart_envelope_le_budget regime)

end

end VPSP.P1GeometricPosteriorLaw

#print axioms
  VPSP.P1GeometricPosteriorLaw.localizedPosterior_totalVariation_tendsto_of_gaussianTubeCertificate
#print axioms
  VPSP.P1GeometricPosteriorLaw.eventually_localizedPosterior_isProbability_of_gaussianTubeCertificate
#print axioms
  VPSP.P1GeometricPosteriorLaw.localizedPosterior_totalVariation_tendsto_of_uniformTubeGeometryRegime
