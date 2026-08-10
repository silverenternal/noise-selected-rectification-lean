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

The coordinate transport is additionally proved Lebesgue-volume preserving.
What remains deliberately outside this module is the normalized
`withDensity` posterior pushforward (including its normalising constant) and
any generic nonlinear coarea conclusion.  Thus the periodic calibration is
strong enough to support a later exact posterior transport, but does not use
P1's concrete law as a shortcut around the still-open generic NSR-S step.
-/

namespace VPSP.P2NSRSPeriodicP1Calibration

open MeasureTheory
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicTaylorCertificate
open VPSP.P2NSRSPeriodicSheetDerivative

noncomputable section

/-- The measurable coordinate equivalence underlying `pairToPlane`: first
turn a pair into a two-coordinate function, then equip it with its Euclidean
`L²` norm.  Unlike the raw product norm, this is volume preserving. -/
noncomputable def periodicPairToPlaneMeasurableEquiv :
  (ℝ × ℝ) ≃ᵐ Plane :=
  (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm.trans
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

/-- The measure equivalence is definitionally the coordinate transport used
by the NSR-S periodic witness. -/
theorem periodicPairToPlaneMeasurableEquiv_apply (z : ℝ × ℝ) :
    periodicPairToPlaneMeasurableEquiv z = pairToPlane z := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  ext i
  fin_cases i <;> simp [periodicPairToPlaneMeasurableEquiv, pairToPlane]

/-- The literal product-to-Euclidean coordinate transport preserves Lebesgue
volume.  This is an exact finite-dimensional statement, not an appeal to a
generic coarea theorem. -/
theorem measurePreserving_pairToPlane :
    MeasurePreserving pairToPlane volume volume := by
  have hpair : MeasurePreserving
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm volume volume :=
    (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).symm
  have heuclidean : MeasurePreserving
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 2)
  have htransport : MeasurePreserving periodicPairToPlaneMeasurableEquiv volume volume :=
    hpair.trans heuclidean
  have htransport_eq : pairToPlane = periodicPairToPlaneMeasurableEquiv := by
    funext z
    exact (periodicPairToPlaneMeasurableEquiv_apply z).symm
  rw [htransport_eq]
  exact htransport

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
after the later normalized `withDensity` transport is written explicitly. -/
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
#print axioms VPSP.P2NSRSPeriodicP1Calibration.measurePreserving_pairToPlane
