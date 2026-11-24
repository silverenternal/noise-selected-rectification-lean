import Mathlib
import Research.NoiseSelectedRectification.R4BranchAdaptedProbabilityDensityCertificates20260924
import Research.NoiseSelectedRectification.R4DensitySignedVariationBridge20260924

/-!
# Probability-measure certificates for the R4 display-(14) densities

The preceding density atom proves nonnegativity, integrability, and unit
Lebesgue integral for the two literal normalized display-(14) expressions.
This module supplies the missing exact-object bridge from those certificates
to Mathlib's `IsProbabilityMeasure` predicate for their `withDensity`
measures.

No supremum-over-events total-variation identity is asserted here.
-/

namespace VPSP.R4BranchAdaptedProbabilityMeasureCertificates20260924

noncomputable section

open MeasureTheory
open scoped ENNReal
open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924
open VPSP.R4BranchAdaptedCanonicalGeometryAtom
open VPSP.R4BranchAdaptedNearestContactWeightAtom
open VPSP.R4BranchAdaptedProbabilityDensityCertificates20260924
open VPSP.R4DensitySignedVariationBridge20260924
open VPSP.R4AllSeparationUniformRatio20260924
open VPSP.R4PositiveSeparationUniformRatio20260924

/-- A nonnegative integrable real density of Lebesgue integral one induces a
probability measure through the literal `ENNReal.ofReal` `withDensity`
construction used by the R4 signed-variation bridge. -/
theorem isProbabilityMeasure_r4DensityMeasure_of_certificate
    {p : ℝ → ℝ} (hp : LebesgueProbabilityDensityCertificate p) :
    IsProbabilityMeasure (r4DensityMeasure p) := by
  rw [isProbabilityMeasure_iff]
  change (volume.withDensity fun y : ℝ => ENNReal.ofReal (p y)) Set.univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal hp.integrable
    (Filter.Eventually.of_forall hp.nonneg), hp.integral_eq_one]
  norm_num

/-- Under the exact display-(14) assumptions, including global prior
nonnegativity, the literal normalized raw expression defines a probability
measure on `ℝ`. -/
theorem rawDensityMeasure_isProbabilityMeasure
    {m n : ℕ} {ρ : ℝ → ℝ} {A α δ L τ M : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hρ : Measurable ρ)
    (hρnonneg : ∀ x : ℝ, 0 ≤ ρ x) (hbound : ∀ x : ℝ, ‖ρ x‖ ≤ M)
    (hholder : ∀ x z : ℝ, |ρ x - ρ z| ≤ A * |x - z| ^ α)
    (hA : 0 < A) (hα : 0 < α) (hδ : 0 ≤ δ) (hρ0 : 0 < ρ 0)
    (hτeq : τ = δ * L)
    (hτsmall : |τ| ≤ (ρ 0 / (2 * A)) ^ (1 / α))
    (hmargin : 2 * A * δ ^ α * max (compactPositiveUniformConstant m n α)
      (largePositiveUniformConstant m n α) / ρ 0 < 1) :
    IsProbabilityMeasure
      (r4DensityMeasure
        (fun y : ℝ => (ρ (δ * y) * h m n L y) /
          (∫ z : ℝ, ρ (δ * z) * h m n L z))) := by
  apply isProbabilityMeasure_r4DensityMeasure_of_certificate
  exact rawProbabilityDensityCertificate hm hn hρ hρnonneg hbound hholder hA
    hα hδ hρ0 hτeq hτsmall hmargin

/-- Under the same literal parameters and prior premise, the normalized
selected-contact expression defines a probability measure on `ℝ`. -/
theorem selectedDensityMeasure_isProbabilityMeasure
    {m n : ℕ} {ρ : ℝ → ℝ} {A α δ L τ : ℝ}
    (hm : 0 < m) (hn : 0 < n)
    (hρnonneg : ∀ x : ℝ, 0 ≤ ρ x)
    (hholder : ∀ x z : ℝ, |ρ x - ρ z| ≤ A * |x - z| ^ α)
    (hA : 0 < A) (hα : 0 < α) (hρ0 : 0 < ρ 0)
    (hτeq : τ = δ * L)
    (hτsmall : |τ| ≤ (ρ 0 / (2 * A)) ^ (1 / α)) :
    IsProbabilityMeasure
      (r4DensityMeasure
        (fun y : ℝ => (nearestContactWeight ρ δ L y * h m n L y) /
          (∫ z : ℝ, nearestContactWeight ρ δ L z * h m n L z))) := by
  apply isProbabilityMeasure_r4DensityMeasure_of_certificate
  exact selectedProbabilityDensityCertificate hm hn hρnonneg hholder hA hα
    hρ0 hτeq hτsmall

#print axioms isProbabilityMeasure_r4DensityMeasure_of_certificate
#print axioms rawDensityMeasure_isProbabilityMeasure
#print axioms selectedDensityMeasure_isProbabilityMeasure

end

end VPSP.R4BranchAdaptedProbabilityMeasureCertificates20260924
