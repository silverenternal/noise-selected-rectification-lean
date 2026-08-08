import Research.NoiseSelectedRectification.RadialTwistMidpointOneCirclePrelimitTail

/-!
# Angular lift of the one-circle midpoint tube limit

The radial twist, OU contraction, and Gaussian likelihood are rotation
equivariant.  This file uses that exact symmetry to lift the proved normal
fibre limit to one complete caustic circle.  No angular constancy is assumed:
it is derived from the actual positive-refresh centre.

This closes the full-angle asymptotic for one fixed circle.  It still neither
controls the complement of all caustic tubes nor interchanges the refresh
limit with the countable circle sum.
-/

namespace VPSP.RadialTwistMidpointOneCircleAngularLift

open Filter Topology Set MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.RadialTwistOUContractedSurjectivity
open VPSP.RadialTwistMidpointPosteriorVelocity
open VPSP.RadialTwistMidpointCausticCircleNormalRemainder
open VPSP.RadialTwistMidpointCausticTubeCoordinates
open VPSP.RadialTwistMidpointOneCircleGaussianScaling
open VPSP.RadialTwistMidpointOneCircleFullNormal
open VPSP.RadialTwistMidpointOneCirclePrelimitTail

noncomputable section

theorem causticTubeCoordinate_eq_rotate_axis
    (r φ h : ℝ) :
    causticTubeCoordinate r (φ, h) = rotate φ (r + h, 0) := by
  ext <;> simp [causticTubeCoordinate, rotate] <;> ring

/-- The actual contracted midpoint tube centre is exactly a rotation of the
axis centre, at every positive or negative refresh scale. -/
theorem actualMidpointTubeCentre_eq_rotate_axis
    (κ r ε φ u : ℝ) :
    actualMidpointTubeCentre κ r ε φ u =
      rotate φ (actualMidpointTubeCentre κ r ε 0 u) := by
  unfold actualMidpointTubeCentre
  rw [causticTubeCoordinate_eq_rotate_axis]
  rw [ouContractedInterpolation_rotate]
  have hzero : causticTubeCoordinate r (0, ε * u) = (r + ε * u, 0) := by
    ext <;> simp [causticTubeCoordinate]
  rw [hzero]

theorem rescaledActualMidpointTubeCentre_eq_rotate_axis
    (κ r ε φ u : ℝ) :
    rescaledActualMidpointTubeCentre κ r ε φ u =
      rotate φ (rescaledActualMidpointTubeCentre κ r ε 0 u) := by
  unfold rescaledActualMidpointTubeCentre
  rw [actualMidpointTubeCentre_eq_rotate_axis]
  exact (rotate_smul φ ε⁻¹ _).symm

theorem radiusSquared_rescaledActualMidpointTubeCentre_independent
    (κ r ε φ u : ℝ) :
    radiusSquared (rescaledActualMidpointTubeCentre κ r ε φ u) =
      radiusSquared (rescaledActualMidpointTubeCentre κ r ε 0 u) := by
  rw [rescaledActualMidpointTubeCentre_eq_rotate_axis, radiusSquared_rotate]

/-- The actual rescaled positive-refresh likelihood is independent of the
angular coordinate. -/
theorem rescaledOneCircleLikelihoodIntegrand_independent
    {ε : ℝ} (hε : ε ≠ 0) (κ r φ u : ℝ) :
    rescaledOneCircleLikelihoodIntegrand κ r ε (φ, u) =
      rescaledOneCircleLikelihoodIntegrand κ r ε (0, u) := by
  rw [rescaledOneCircleLikelihoodIntegrand_eq_profile hε]
  rw [rescaledOneCircleLikelihoodIntegrand_eq_profile hε]
  rw [radiusSquared_rescaledActualMidpointTubeCentre_independent]

theorem physicalTubeNormalIntegrand_independent
    {ε : ℝ} (hε : ε ≠ 0) (κ r δ φ u : ℝ) :
    physicalTubeNormalIntegrand κ r δ φ ε u =
      physicalTubeNormalIntegrand κ r δ 0 ε u := by
  unfold physicalTubeNormalIntegrand
  by_cases hu : u ∈ physicalRescaledNormalSet δ ε
  · simp only [Set.indicator_of_mem hu]
    exact rescaledOneCircleLikelihoodIntegrand_independent hε κ r φ u
  · simp [Set.indicator_of_notMem hu]

theorem physicalTubeNormalContribution_independent
    {ε : ℝ} (hε : ε ≠ 0) (κ r δ φ : ℝ) :
    physicalTubeNormalContribution κ r δ φ ε =
      physicalTubeNormalContribution κ r δ 0 ε := by
  unfold physicalTubeNormalContribution
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u =>
    physicalTubeNormalIntegrand_independent hε κ r δ φ u

/-- Actual contribution of one complete angular period and its fixed physical
normal tube. -/
def fullAngularPhysicalTubeContribution
    (κ r δ ε : ℝ) : ℝ :=
  ∫ φ in Ioc (0 : ℝ) (2 * Real.pi),
    physicalTubeNormalContribution κ r δ φ ε ∂volume

theorem fullAngularPhysicalTubeContribution_eq
    {ε : ℝ} (hε : ε ≠ 0) (κ r δ : ℝ) :
    fullAngularPhysicalTubeContribution κ r δ ε =
      (2 * Real.pi) * physicalTubeNormalContribution κ r δ 0 ε := by
  unfold fullAngularPhysicalTubeContribution
  have hfun : (fun φ : ℝ => physicalTubeNormalContribution κ r δ φ ε) =
      fun _ : ℝ => physicalTubeNormalContribution κ r δ 0 ε := by
    funext φ
    exact physicalTubeNormalContribution_independent hε κ r δ φ
  rw [hfun]
  simp [Real.pi_pos.le]

/-- Full one-circle positive-refresh tube contribution converges to the exact
Morse--Bott coefficient.  Both the growing normal cutoff and the complete
angular period have now been handled for this fixed circle. -/
theorem exists_fullAngularPhysicalTubeContribution_tendsto
    {κ r : ℝ} (hκ : κ ≠ 0) (hr : 0 < r)
    (hradius : r ^ 2 ∈ midpointCausticRadiusSqSet κ) :
    ∃ δ > 0,
      Tendsto (fun ε : ℝ =>
        fullAngularPhysicalTubeContribution κ r δ ε)
        (𝓝[>] 0) (𝓝 (oneCircleFullTubeCoefficient κ r)) := by
  obtain ⟨δ, hδ, hnormal⟩ :=
    exists_physicalTubeNormalContribution_tendsto hκ hr hradius
  refine ⟨δ, hδ, ?_⟩
  have hconst : Tendsto (fun _ : ℝ => 2 * Real.pi)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.pi)) := tendsto_const_nhds
  have hscaled := hconst.mul (hnormal 0)
  rw [show oneCircleFullTubeCoefficient κ r =
      (2 * Real.pi) * oneCircleFullNormalCoefficient κ r by rfl]
  apply hscaled.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (fullAngularPhysicalTubeContribution_eq (ne_of_gt hε) κ r δ).symm

end

end VPSP.RadialTwistMidpointOneCircleAngularLift

#print axioms VPSP.RadialTwistMidpointOneCircleAngularLift.rescaledOneCircleLikelihoodIntegrand_independent
#print axioms VPSP.RadialTwistMidpointOneCircleAngularLift.exists_fullAngularPhysicalTubeContribution_tendsto
