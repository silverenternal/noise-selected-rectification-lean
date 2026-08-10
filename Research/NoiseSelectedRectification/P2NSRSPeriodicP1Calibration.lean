import Research.NoiseSelectedRectification.P2NSRSPeriodicSheetDerivative
import Research.NoiseSelectedRectification.P2NSRSPeriodicTaylorCertificate
import Research.NoiseSelectedRectification.P2NSRSGaussianPriorCompatibility
import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionGaussianTail

/-!
# Exact periodic calibration between P1 and NSR-S

The P1 periodic posterior theorem was proved on raw product coordinates,
whereas NSR-S uses the Euclidean `Plane` ambient.  This module proves the
pointwise identities which make that relationship substantive: after the
explicit coordinate transport, the forward residual, its squared energy, the
Gaussian factor, and the finite-noise likelihood are exactly the P1 objects.

This is deliberately *not* a measure-transport theorem.  In particular it
does not claim that product `volume` has already been pushed forward to the
Euclidean ambient, nor does it use P1's concrete posterior law as a shortcut
around the still-open generic nonlinear coarea step.  It is the precise
positive-instance calibration needed to state that both developments study
the same physical likelihood before their respective measure arguments begin.
-/

namespace VPSP.P2NSRSPeriodicP1Calibration

open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicTaylorCertificate
open VPSP.P2NSRSPeriodicSheetDerivative

noncomputable section

/-- The NSR-S Euclidean forward map is exactly the explicit transport of the
P1 periodic residual. -/
theorem periodicPlaneForward_pairToPlane (z : ℝ × ℝ) :
    periodicPlaneForward (pairToPlane z) = pairToPlane (periodicMixedForward z) := by
  simp [periodicPlaneForward, planeToPair_pairToPlane]

/-- The periodic target is the Euclidean origin. -/
theorem periodicPlaneTarget_eq_zero : periodicPlaneTarget = 0 := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  ext i
  fin_cases i <;> simp [periodicPlaneTarget, pairToPlane]

/-- The literal NSR-S residual agrees pointwise with the transported P1
residual.  This is stronger than equality of their zero fibres. -/
theorem periodicNSRS_residual_pairToPlane (z : ℝ × ℝ) :
    periodicNSRSSkeleton.residual (pairToPlane z) = pairToPlane (periodicMixedForward z) := by
  unfold NSRSFibreSkeleton.residual
  rw [show periodicNSRSSkeleton.forward = periodicPlaneForward by rfl,
    periodicPlaneForward_pairToPlane,
    show periodicNSRSSkeleton.target = periodicPlaneTarget by rfl,
    periodicPlaneTarget_eq_zero]
  simpa using (pairToPlane_sub (periodicMixedForward z) (0, 0)).symm

/-- Squared residual energy is invariant under the explicit coordinate
transport.  Thus no proxy energy enters the NSR-S periodic calibration. -/
theorem periodicNSRS_residualEnergy_pairToPlane (z : ℝ × ℝ) :
    residualEnergy periodicNSRSSkeleton (pairToPlane z) = periodicMixedEnergy z := by
  unfold residualEnergy periodicMixedEnergy
  rw [periodicNSRS_residual_pairToPlane, norm_sq_pairToPlane]

/-- The ambient NSR-S Gaussian factor is the P1 Gaussian factor after
transport.  P1 leaves the common normalising constant out; it cancels only
after a separately proved measure-transport statement. -/
theorem periodicNSRS_gaussianWeight_pairToPlane (z : ℝ × ℝ) :
    periodicNSRSSkeleton.gaussianWeight (pairToPlane z) = periodicGaussianPrior z := by
  unfold NSRSFibreSkeleton.gaussianWeight periodicGaussianPrior
  rw [norm_sq_pairToPlane]

/-- The finite-noise NSR-S likelihood is exactly P1's physical likelihood at
the corresponding point. -/
theorem periodicNSRS_likelihood_pairToPlane (epsilon : ℝ) (z : ℝ × ℝ) :
    residualGaussianLikelihood periodicNSRSSkeleton epsilon (pairToPlane z) =
      periodicAmbientLikelihood epsilon z := by
  unfold residualGaussianLikelihood periodicAmbientLikelihood
  rw [periodicNSRS_residual_pairToPlane, norm_sq_pairToPlane]
  simp only [periodicMixedEnergy]

/-- The complete unnormalised volume-density kernel agrees pointwise.  This
is the usable calibration statement for later posterior transport work. -/
theorem periodicNSRS_volumeKernel_pairToPlane (epsilon : ℝ) (z : ℝ × ℝ) :
    periodicNSRSSkeleton.gaussianWeight (pairToPlane z) *
        residualGaussianLikelihood periodicNSRSSkeleton epsilon (pairToPlane z) =
      periodicPosteriorDensity epsilon z := by
  rw [periodicNSRS_gaussianWeight_pairToPlane, periodicNSRS_likelihood_pairToPlane]
  rfl

end

end VPSP.P2NSRSPeriodicP1Calibration

#print axioms VPSP.P2NSRSPeriodicP1Calibration.periodicNSRS_residual_pairToPlane
#print axioms VPSP.P2NSRSPeriodicP1Calibration.periodicNSRS_residualEnergy_pairToPlane
#print axioms VPSP.P2NSRSPeriodicP1Calibration.periodicNSRS_volumeKernel_pairToPlane
