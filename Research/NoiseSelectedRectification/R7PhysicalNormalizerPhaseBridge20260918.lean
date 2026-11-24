import Research.NoiseSelectedRectification.R7ScalarManuscriptNormalizerScaleBridgeAtom
import Research.NoiseSelectedRectification.R7LogTailScalarPhaseRootAtoms

/-!
# Exact physical-normalizer / equation-(49) bridge

The equation-(49) scalar normalizer is written in a rescaled convention.  This
file records the reverse identity in the direction used by the physical
Gaussian posterior: the iterated (prior-times-likelihood) normalizer is
`exp (-L) / sqrt (2*pi)` times `K`.  No asymptotic, root, or phase limit is
used here; all analytic hypotheses needed for an eventual limit remain
outside this exact algebraic bridge.
-/

namespace VPSP.R7PhysicalNormalizerPhaseBridge20260918

open MeasureTheory
open VPSP.R7LogTailScalarGaussianNormalizer
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7LogTailScalarPhaseFactorization
open VPSP.R7ScalarManuscriptNormalizerScaleBridgeAtom

noncomputable section

/-- The physical iterated Gaussian prior/likelihood normalizer. -/
def scalarPhysicalIteratedNormalizer (L beta : ℝ) : ℝ :=
  ∫ x : ℝ, scalarStandardGaussianDensity x *
    (∫ y : ℝ, scalarStandardGaussianDensity y *
      scalarLogTailFibreLikelihood
        (scalarPolynomialPhaseCoefficient beta x) (Real.exp (-L)) y)

/-- Exact reverse scale bridge from the manuscript normalizer `K` to the
physical iterated normalizer.  This is an identity at every finite `(L,beta)`;
it does not identify a limiting phase or prove any convergence. -/
theorem scalarPhysicalIteratedNormalizer_eq_exp_neg_scale_mul_K
    (L beta : ℝ) :
    scalarPhysicalIteratedNormalizer L beta =
      Real.exp (-L) / Real.sqrt (2 * Real.pi) * scalarEquation49K L beta := by
  unfold scalarPhysicalIteratedNormalizer
  rw [scalar_iteratedGaussianTiltNormalizer_eq_equation49]

/-- At a literal critical root, the fibre soft cutoff takes its exact
`2^(-1/2)` value.  This is the pointwise phase bridge used by root-based
moving-head arguments; it is still a statement about the scalar model only. -/
theorem scalarGaussianFibreNormalizer_at_critical_root
    {L T : ℝ}
    (hT : 0 ≤ T)
    (hroot : VPSP.R7LogTailScalarPhaseRootAtoms.scalarLogTailPhase
      1 L ((1 : ℝ) / 2) T = 0) :
    (∫ y : ℝ,
      scalarStandardGaussianDensity y *
        scalarLogTailFibreLikelihood
          (scalarPolynomialPhaseCoefficient ((1 : ℝ) / 2) (Real.sqrt T))
          (Real.exp (-L)) y) = (2 : ℝ) ^ (-((1 : ℝ) / 2)) := by
  have hphase : VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase
      L ((1 : ℝ) / 2) (Real.sqrt T) = 0 := by
    unfold VPSP.R7LogTailScalarPhaseRootAtoms.scalarLogTailPhase at hroot
    unfold VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase
    rw [Real.sq_sqrt hT]
    simpa using hroot
  rw [scalarGaussianFibreNormalizer_eq_phaseFactoredSoftCutoff]
  rw [hphase]
  norm_num

end

end VPSP.R7PhysicalNormalizerPhaseBridge20260918

#print axioms VPSP.R7PhysicalNormalizerPhaseBridge20260918.scalarPhysicalIteratedNormalizer_eq_exp_neg_scale_mul_K
#print axioms VPSP.R7PhysicalNormalizerPhaseBridge20260918.scalarGaussianFibreNormalizer_at_critical_root
