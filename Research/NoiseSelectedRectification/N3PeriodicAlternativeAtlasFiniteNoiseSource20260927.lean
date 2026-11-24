import Research.NoiseSelectedRectification.N3PeriodicAlternativeAtlasCountableCOV20260927
import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionGaussianTail

/-! The finite-noise physical source weight for the replacement periodic atlas.
This is the actual Gaussian prior evaluated at the physical source point times
the Gaussian likelihood of the complete two-component periodic forward map.
All integrability and countable evidence identities are source-coordinate
statements; they do not posit a full-forward inverse density on the sheet. -/
namespace VPSP.N3PeriodicAlternativeAtlasFiniteNoiseSource20260927

open Set MeasureTheory
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.N3PeriodicAlternativeAtlasCountableCOV20260927

noncomputable section

def finiteNoisePhysicalOutputTest (epsilon : ℝ) (w : ℝ × ℝ) : ℝ :=
  Real.exp (-(w.1 ^ 2 + w.2 ^ 2) / (2 * epsilon ^ 2))

def finiteNoisePhysicalSourceWeight (epsilon : ℝ) (p : ℝ × ℝ) : ℝ :=
  periodicGaussianPrior p *
    finiteNoisePhysicalOutputTest epsilon (periodicMixedForward p)

theorem finiteNoisePhysicalOutputTest_comp (epsilon : ℝ) (p : ℝ × ℝ) :
    finiteNoisePhysicalOutputTest epsilon (periodicMixedForward p) =
      periodicAmbientLikelihood epsilon p := by
  rfl

theorem finiteNoisePhysicalSourceWeight_eq_posteriorDensity
    (epsilon : ℝ) (p : ℝ × ℝ) :
    finiteNoisePhysicalSourceWeight epsilon p =
      periodicPosteriorDensity epsilon p := by
  rfl

theorem finiteNoisePhysicalSourceWeight_nonneg
    (epsilon : ℝ) (p : ℝ × ℝ) :
    0 ≤ finiteNoisePhysicalSourceWeight epsilon p := by
  rw [finiteNoisePhysicalSourceWeight_eq_posteriorDensity]
  exact periodicPosteriorDensity_nonneg epsilon p

theorem finiteNoisePhysicalSourceWeight_le_prior
    (epsilon : ℝ) (p : ℝ × ℝ) :
    finiteNoisePhysicalSourceWeight epsilon p ≤ periodicGaussianPrior p := by
  rw [finiteNoisePhysicalSourceWeight_eq_posteriorDensity]
  exact periodicPosteriorDensity_le_prior epsilon p

/-- The actual physical prior makes the infinite sheet plus countably many
isolated roots integrable at every finite noise scale. -/
theorem integrable_finiteNoisePhysicalSourceWeight (epsilon : ℝ) :
    Integrable (finiteNoisePhysicalSourceWeight epsilon) volume := by
  have hfun : finiteNoisePhysicalSourceWeight epsilon =
      periodicPosteriorDensity epsilon := by
    funext p
    exact finiteNoisePhysicalSourceWeight_eq_posteriorDensity epsilon p
  rw [hfun]
  exact integrable_periodicPosteriorDensity epsilon

theorem finiteNoisePhysicalRootEvidence_hasSum
    {r : ℝ} (hr : r ≤ 1 / 4) (epsilon : ℝ) :
    HasSum (fun n : ℤ =>
      ∫ p in rootPairCell r n,
        periodicGaussianPrior p *
          finiteNoisePhysicalOutputTest epsilon (periodicMixedForward p) ∂volume)
      (∫ p in ⋃ n : ℤ, rootPairCell r n,
        periodicGaussianPrior p *
          finiteNoisePhysicalOutputTest epsilon (periodicMixedForward p) ∂volume) := by
  exact MeasureTheory.hasSum_integral_iUnion
    (fun n => (rootPairCell_isOpen r n).measurableSet)
    (rootPairCell_pairwise_disjoint hr)
    (integrable_finiteNoisePhysicalSourceWeight epsilon).integrableOn

/-- Concrete finite-noise source evidence, with the same actual physical
likelihood in the sheet and every isolated root cell. -/
theorem finiteNoisePhysicalAtlasEvidence_decomposition
    {r : ℝ} (hr : r ≤ 1 / 4) (epsilon : ℝ) :
    ∫ p in pairAtlas r,
      periodicGaussianPrior p *
        finiteNoisePhysicalOutputTest epsilon (periodicMixedForward p) ∂volume =
      (∫ p in sheetPairCell,
        periodicGaussianPrior p *
          finiteNoisePhysicalOutputTest epsilon (periodicMixedForward p) ∂volume) +
      ∑' n : ℤ, ∫ p in rootPairCell r n,
        periodicGaussianPrior p *
          finiteNoisePhysicalOutputTest epsilon (periodicMixedForward p) ∂volume := by
  exact pairAtlas_integral_decomposition hr
    (finiteNoisePhysicalSourceWeight epsilon)
    (integrable_finiteNoisePhysicalSourceWeight epsilon).integrableOn

#print axioms integrable_finiteNoisePhysicalSourceWeight
#print axioms finiteNoisePhysicalRootEvidence_hasSum
#print axioms finiteNoisePhysicalAtlasEvidence_decomposition

end
end VPSP.N3PeriodicAlternativeAtlasFiniteNoiseSource20260927
