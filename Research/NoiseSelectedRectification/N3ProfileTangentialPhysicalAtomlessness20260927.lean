import Research.NoiseSelectedRectification.N3ProfileTangentialAtomlessness20260927
import Research.NoiseSelectedRectification.N3ProfileTangentialCountableRootNull20260927
import Research.NoiseSelectedRectification.N3ProfileClassPhysicalPosteriorBL20260927

/-! The atomlessness obstruction instantiated with the *actual* full-plane
Gaussian likelihood and its full-evidence normalizer. This is a physical
posterior density, not an arbitrary withDensity weight. -/

namespace VPSP.N3ProfileTangentialPhysicalAtomlessness20260927

open MeasureTheory
open VPSP.P1PeriodicCleanFibreClass
open VPSP.N2ProfileClassPhysicalCemetery20260927
open VPSP.N3ProfileTangentialAtomlessness20260927
open VPSP.N3ProfileTangentialCountableRootNull20260927
open VPSP.N3ProfileClassPhysicalPosteriorBL20260927

noncomputable section

theorem profileClassDensity_integral_pos
    (profile : PeriodicSimpleRootProfile) (ε : ℝ) :
    0 < ∫ z : ℝ × ℝ, profileClassDensity profile ε z ∂volume := by
  have hcont : Continuous (profileClassDensity profile ε) := by
    unfold profileClassDensity
      VPSP.P1PeriodicCleanFibreClass.PeriodicSimpleRootProfile.energy
      VPSP.P1PeriodicCleanFibreClass.PeriodicSimpleRootProfile.forward
      VPSP.P2ProfileGaussianDensity.gaussianPrior
    have hg : Continuous profile.g := profile.contDiff_three.continuous
    fun_prop
  apply integral_pos_of_integrable_nonneg_nonzero (x := (0, 0)) hcont
    (integrable_profileClassDensity profile ε)
    (profileClassDensity_nonneg profile ε)
  unfold profileClassDensity VPSP.P2ProfileGaussianDensity.gaussianPrior
  positivity

/-- The physical Gaussian posterior measure written with precisely the
unnormalized density and evidence integral used in
`profileClassPhysicalPosteriorExpectation`. -/
def profilePhysicalPosteriorMeasure
    (profile : PeriodicSimpleRootProfile) (ε : ℝ) : Measure (ℝ × ℝ) :=
  (volume : Measure (ℝ × ℝ)).withDensity fun z =>
    ENNReal.ofReal (profileClassDensity profile ε z /
      ∫ w : ℝ × ℝ, profileClassDensity profile ε w ∂volume)

instance profilePhysicalPosteriorMeasure_isProbability
    (profile : PeriodicSimpleRootProfile) (ε : ℝ) :
    IsProbabilityMeasure (profilePhysicalPosteriorMeasure profile ε) := by
  let D := ∫ w : ℝ × ℝ, profileClassDensity profile ε w ∂volume
  have hD : 0 < D := profileClassDensity_integral_pos profile ε
  have hfi : Integrable (fun z : ℝ × ℝ =>
      profileClassDensity profile ε z / D) volume :=
    (integrable_profileClassDensity profile ε).div_const D
  have hnonneg : 0 ≤ᵐ[volume] (fun z : ℝ × ℝ =>
      profileClassDensity profile ε z / D) :=
    Filter.Eventually.of_forall fun z =>
      div_nonneg (profileClassDensity_nonneg profile ε z) hD.le
  constructor
  change ((volume : Measure (ℝ × ℝ)).withDensity
    (fun z => ENNReal.ofReal (profileClassDensity profile ε z / D))) Set.univ = 1
  rw [withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal hfi hnonneg]
  rw [integral_div, div_self (ne_of_gt hD)]
  norm_num

/-- The measure is the same Bayes quotient as the genuine physical
posterior expectation used throughout the profile-class theorems. -/
theorem profilePhysicalPosteriorMeasure_integral_eq_expectation
    (profile : PeriodicSimpleRootProfile) (ε : ℝ)
    (test : ℝ × ℝ → ℝ) :
    (∫ z : ℝ × ℝ, test z ∂profilePhysicalPosteriorMeasure profile ε) =
      profileClassPhysicalPosteriorExpectation profile ε test := by
  let D := ∫ w : ℝ × ℝ, profileClassDensity profile ε w ∂volume
  have hD : 0 < D := profileClassDensity_integral_pos profile ε
  have hcont : Continuous (profileClassDensity profile ε) := by
    unfold profileClassDensity
      VPSP.P1PeriodicCleanFibreClass.PeriodicSimpleRootProfile.energy
      VPSP.P1PeriodicCleanFibreClass.PeriodicSimpleRootProfile.forward
      VPSP.P2ProfileGaussianDensity.gaussianPrior
    have hg : Continuous profile.g := profile.contDiff_three.continuous
    fun_prop
  have hmeas : Measurable (fun z : ℝ × ℝ =>
      ENNReal.ofReal (profileClassDensity profile ε z / D)) := by
    fun_prop
  have hfinite : ∀ᵐ z : ℝ × ℝ ∂volume,
      ENNReal.ofReal (profileClassDensity profile ε z / D) < ⊤ := by
    exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  change (∫ z : ℝ × ℝ, test z ∂(volume : Measure (ℝ × ℝ)).withDensity
    (fun z => ENNReal.ofReal (profileClassDensity profile ε z / D))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hmeas hfinite]
  have hpoint : ∀ z : ℝ × ℝ,
      (ENNReal.ofReal (profileClassDensity profile ε z / D)).toReal • test z =
        (profileClassDensity profile ε z * test z) / D := by
    intro z
    rw [ENNReal.toReal_ofReal (div_nonneg
      (profileClassDensity_nonneg profile ε z) hD.le)]
    simp [smul_eq_mul]
    ring
  simp_rw [hpoint]
  rw [integral_div]
  rfl

/-- At every positive noise level the *actual* physical posterior has no
atom in its tangential marginal at any specified root location (indeed at
any real location). -/
theorem profilePhysicalPosterior_tangential_singleton_zero
    (profile : PeriodicSimpleRootProfile) (ε : ℝ) (a : ℝ) :
    ((profilePhysicalPosteriorMeasure profile ε).map Prod.fst) {a} = 0 := by
  exact map_fst_withDensity_singleton_zero
    (fun z => ENNReal.ofReal (profileClassDensity profile ε z /
      ∫ w : ℝ × ℝ, profileClassDensity profile ε w ∂volume)) a

/-- The *entire* countable physical root support is null under the actual
finite-noise tangential posterior. This uses the same full-plane Bayes
measure as `profileClassPhysicalPosteriorExpectation`. -/
theorem profilePhysicalPosterior_tangential_rootSet_zero
    (profile : PeriodicSimpleRootProfile) (ε : ℝ) :
    ((profilePhysicalPosteriorMeasure profile ε).map Prod.fst)
      profile.repeatedRoots = 0 := by
  rw [← tangentialRootSet_eq_repeatedRoots profile]
  exact profile_marginal_rootSet_zero profile
    (fun z => ENNReal.ofReal (profileClassDensity profile ε z /
      ∫ w : ℝ × ℝ, profileClassDensity profile ε w ∂volume))

#print axioms VPSP.N3ProfileTangentialPhysicalAtomlessness20260927.profilePhysicalPosterior_tangential_singleton_zero
#print axioms VPSP.N3ProfileTangentialPhysicalAtomlessness20260927.profilePhysicalPosterior_tangential_rootSet_zero
#print axioms VPSP.N3ProfileTangentialPhysicalAtomlessness20260927.profilePhysicalPosteriorMeasure_integral_eq_expectation
#print axioms VPSP.N3ProfileTangentialPhysicalAtomlessness20260927.profilePhysicalPosteriorMeasure_isProbability

end
end VPSP.N3ProfileTangentialPhysicalAtomlessness20260927
