import Research.NoiseSelectedRectification.RadialTwistOUCoreBoundaryLayer
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Fixed-centre local posterior profile

This file identifies the deterministic first-order profiles seen from one
fixed source root `x₀` at the terminal scale `t = 1 - ε`.  It contains only
exact algebra and ordinary Fréchet differentiability.  No posterior integral,
branch selection, or full rectification statement is made.
-/

namespace VPSP.RadialTwistLocalPosteriorProfile

open Filter Topology Set
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistOUContractedMap

noncomputable section

/-- Directional first-order target response plus the fixed-centre OU drift. -/
def terminalCoreDrift (κ c : ℝ) (x0 ξ : ℝ × ℝ) : ℝ × ℝ :=
  affineRadialTwistDerivative κ x0 ξ +
    (affineRadialTwist κ x0 - ouRetainedScale c • x0)

/-- Target response normalized at the terminal source scale. -/
def normalizedTargetResponse
    (κ c ε : ℝ) (x0 ξ : ℝ × ℝ) : ℝ × ℝ :=
  ε⁻¹ •
    (affineRadialTwist κ (x0 + ε • ξ) -
      ouContractedInterpolation κ c (1 - ε) x0)

/-- Difference quotient of the target twist along a fixed direction. -/
def affineRadialTwistDifferenceQuotient
    (κ ε : ℝ) (x0 ξ : ℝ × ℝ) : ℝ × ℝ :=
  ε⁻¹ •
    (affineRadialTwist κ (x0 + ε • ξ) - affineRadialTwist κ x0)

/-- Contracted-centre increment normalized at the terminal source scale. -/
def normalizedContractedCenterDifference
    (κ c ε : ℝ) (x0 ξ : ℝ × ℝ) : ℝ × ℝ :=
  ε⁻¹ •
    (ouContractedInterpolation κ c (1 - ε) (x0 + ε • ξ) -
      ouContractedInterpolation κ c (1 - ε) x0)

/-- Exact fixed-centre target decomposition for every nonzero terminal gap. -/
theorem normalizedTargetResponse_eq_differenceQuotient_add_drift
    {ε : ℝ} (hε : ε ≠ 0) (κ c : ℝ) (x0 ξ : ℝ × ℝ) :
    normalizedTargetResponse κ c ε x0 ξ =
      affineRadialTwistDifferenceQuotient κ ε x0 ξ +
        (affineRadialTwist κ x0 - ouRetainedScale c • x0) := by
  ext <;>
    simp [normalizedTargetResponse, affineRadialTwistDifferenceQuotient,
      ouContractedInterpolation, smul_eq_mul] <;>
    field_simp [hε] <;> ring

/-- The target twist along `x₀ + ε ξ` has the expected directional
derivative at `ε = 0`. -/
theorem hasDerivAt_affineRadialTwist_along
    (κ : ℝ) (x0 ξ : ℝ × ℝ) :
    HasDerivAt (fun ε : ℝ => affineRadialTwist κ (x0 + ε • ξ))
      (affineRadialTwistDerivative κ x0 ξ) 0 := by
  have hline : HasDerivAt (fun ε : ℝ => x0 + ε • ξ) ξ 0 := by
    simpa using
      ((hasDerivAt_id' (𝕜 := ℝ) 0).smul_const ξ).const_add x0
  have htwist : HasFDerivAt (affineRadialTwist κ)
      (affineRadialTwistDerivative κ x0) (x0 + (0 : ℝ) • ξ) := by
    simpa using hasFDerivAt_affineRadialTwist κ x0
  simpa [Function.comp_def] using htwist.comp_hasDerivAt 0 hline

/-- Fixed-direction difference quotient convergence, with no uniformity in
`ξ` asserted. -/
theorem affineRadialTwistDifferenceQuotient_tendsto
    (κ : ℝ) (x0 ξ : ℝ × ℝ) :
    Tendsto (fun ε : ℝ => affineRadialTwistDifferenceQuotient κ ε x0 ξ)
      (𝓝[≠] 0) (𝓝 (affineRadialTwistDerivative κ x0 ξ)) := by
  simpa [affineRadialTwistDifferenceQuotient] using
    (hasDerivAt_affineRadialTwist_along κ x0 ξ).tendsto_slope_zero

/-- The normalized target response converges to the named terminal drift. -/
theorem normalizedTargetResponse_tendsto_terminalCoreDrift
    (κ c : ℝ) (x0 ξ : ℝ × ℝ) :
    Tendsto (fun ε : ℝ => normalizedTargetResponse κ c ε x0 ξ)
      (𝓝[≠] 0) (𝓝 (terminalCoreDrift κ c x0 ξ)) := by
  have hbase := (affineRadialTwistDifferenceQuotient_tendsto κ x0 ξ).add_const
    (affineRadialTwist κ x0 - ouRetainedScale c • x0)
  apply hbase.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (normalizedTargetResponse_eq_differenceQuotient_add_drift
    hε κ c x0 ξ).symm

/-- Exact first-order decomposition of the contracted-centre increment. -/
theorem normalizedContractedCenterDifference_eq
    {ε : ℝ} (hε : ε ≠ 0) (κ c : ℝ) (x0 ξ : ℝ × ℝ) :
    normalizedContractedCenterDifference κ c ε x0 ξ =
      ε • (ouRetainedScale c • ξ) +
        (1 - ε) • affineRadialTwistDifferenceQuotient κ ε x0 ξ := by
  ext <;>
    simp [normalizedContractedCenterDifference,
      affineRadialTwistDifferenceQuotient, ouContractedInterpolation,
      smul_eq_mul] <;>
    field_simp [hε] <;> ring

/-- At a fixed source direction, the normalized contracted-centre difference
converges to the target derivative.  The retained-source term carries an
extra factor `ε` and vanishes. -/
theorem normalizedContractedCenterDifference_tendsto
    (κ c : ℝ) (x0 ξ : ℝ × ℝ) :
    Tendsto
      (fun ε : ℝ => normalizedContractedCenterDifference κ c ε x0 ξ)
      (𝓝[≠] 0) (𝓝 (affineRadialTwistDerivative κ x0 ξ)) := by
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left inf_le_left
  have hεzero : Tendsto (fun ε : ℝ => ε • (ouRetainedScale c • ξ))
      (𝓝[≠] 0) (𝓝 0) := by
    simpa using hid.smul_const (ouRetainedScale c • ξ)
  have hone : Tendsto (fun ε : ℝ => 1 - ε) (𝓝[≠] 0) (𝓝 1) := by
    have hconst : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[≠] 0) (𝓝 1) :=
      tendsto_const_nhds
    simpa using hconst.sub hid
  have hquot := affineRadialTwistDifferenceQuotient_tendsto κ x0 ξ
  have hsum := hεzero.add (hone.smul hquot)
  have hsum' : Tendsto
      (fun ε : ℝ => ε • (ouRetainedScale c • ξ) +
        (1 - ε) • affineRadialTwistDifferenceQuotient κ ε x0 ξ)
      (𝓝[≠] 0) (𝓝 (affineRadialTwistDerivative κ x0 ξ)) := by
    simpa using hsum
  apply hsum'.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (normalizedContractedCenterDifference_eq hε κ c x0 ξ).symm

end

end VPSP.RadialTwistLocalPosteriorProfile

#print axioms VPSP.RadialTwistLocalPosteriorProfile.normalizedTargetResponse_eq_differenceQuotient_add_drift
#print axioms VPSP.RadialTwistLocalPosteriorProfile.affineRadialTwistDifferenceQuotient_tendsto
#print axioms VPSP.RadialTwistLocalPosteriorProfile.normalizedTargetResponse_tendsto_terminalCoreDrift
#print axioms VPSP.RadialTwistLocalPosteriorProfile.normalizedContractedCenterDifference_tendsto
