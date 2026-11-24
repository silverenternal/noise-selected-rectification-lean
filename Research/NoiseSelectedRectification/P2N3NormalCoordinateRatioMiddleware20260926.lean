import Research.NoiseSelectedRectification.CleanStratumGaussianLocalization

/-!
# N3 normal-coordinate product-profile ratio middleware

This file packages the two dominated-convergence limits supplied by a clean
normal-coordinate chart into a quotient limit.  It is deliberately a chart
coordinate middleware: identification of an actual physical cell with the
chart product, Jacobian transport, and the off-cell remainder estimate remain
explicit caller obligations.
-/

namespace VPSP.P2N3NormalCoordinateRatioMiddleware20260926

open Filter Topology MeasureTheory
open VPSP.CleanStratumGaussianLocalization

noncomputable section

variable {S N : Type*} [MeasurableSpace S] [MeasurableSpace N]
variable (muS : Measure S) (muN : Measure N)
variable [SFinite muS] [SFinite muN]

/-- Quotient limit for two normal-coordinate product profiles.  Each profile
is localized by the same normal kernel and has its own integrable envelope and
pointwise tangential limit.  The nonzero denominator is kept explicit.
-/
theorem tendsto_product_profile_ratio
    (normalKernel : N → ℝ)
    (numDensity denDensity : ℝ → S × N → ℝ)
    (numTangent denTangent : S → ℝ)
    (numEnvelope denEnvelope : S × N → ℝ)
    (hnumEnvelope : Integrable numEnvelope (muS.prod muN))
    (hdenEnvelope : Integrable denEnvelope (muS.prod muN))
    (hnumMeas : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable
        (fun p ↦ numDensity epsilon p * normalKernel p.2)
        (muS.prod muN))
    (hdenMeas : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable
        (fun p ↦ denDensity epsilon p * normalKernel p.2)
        (muS.prod muN))
    (hnumDom : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᵐ p ∂(muS.prod muN),
        ‖numDensity epsilon p * normalKernel p.2‖ ≤ numEnvelope p)
    (hdenDom : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᵐ p ∂(muS.prod muN),
        ‖denDensity epsilon p * normalKernel p.2‖ ≤ denEnvelope p)
    (hnumPointwise : ∀ᵐ p ∂(muS.prod muN),
      Tendsto (fun epsilon : ℝ ↦ numDensity epsilon p)
        (𝓝[>] (0 : ℝ)) (𝓝 (numTangent p.1)))
    (hdenPointwise : ∀ᵐ p ∂(muS.prod muN),
      Tendsto (fun epsilon : ℝ ↦ denDensity epsilon p)
        (𝓝[>] (0 : ℝ)) (𝓝 (denTangent p.1)))
    (hD : (∫ s, denTangent s ∂muS) *
      (∫ n, normalKernel n ∂muN) ≠ 0) :
    Tendsto
      (fun epsilon : ℝ ↦
        (∫ p, numDensity epsilon p * normalKernel p.2
          ∂(muS.prod muN)) /
        (∫ p, denDensity epsilon p * normalKernel p.2
          ∂(muS.prod muN)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (((∫ s, numTangent s ∂muS) *
        ∫ n, normalKernel n ∂muN) /
        ((∫ s, denTangent s ∂muS) *
          ∫ n, normalKernel n ∂muN))) := by
  have hnum := cleanProductProfile_localizes muS muN normalKernel
    numDensity numTangent numEnvelope hnumEnvelope hnumMeas hnumDom
    hnumPointwise
  have hden := cleanProductProfile_localizes muS muN normalKernel
    denDensity denTangent denEnvelope hdenEnvelope hdenMeas hdenDom
    hdenPointwise
  exact hnum.div hden hD

end
end VPSP.P2N3NormalCoordinateRatioMiddleware20260926

#print axioms VPSP.P2N3NormalCoordinateRatioMiddleware20260926.tendsto_product_profile_ratio
