import Research.NoiseSelectedRectification.N2ProfileClassIsolatedAtoms20260927
import Research.NoiseSelectedRectification.P2ProfileIsolatedChangeOfVariables

/-! Physical change of variables for the profile-class isolated cells. -/

namespace VPSP.N2ProfileClassIsolatedPhysicalCOV20260927

open Filter Topology MeasureTheory Set
open VPSP.P1PeriodicCleanFibreClass
open VPSP.P1PeriodicCleanFibreClass.PeriodicSimpleRootProfile
open VPSP.N2ProfileClassIsolatedAtoms20260927
open VPSP.P2NSRSGaussianDensityPrior

noncomputable section

def profilePhysicalDensity (profile : PeriodicSimpleRootProfile)
    (ε : ℝ) (z : ℝ × ℝ) : ℝ :=
  standardGaussianNormalizingConstant 2 *
    Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / 2) *
      Real.exp (-profile.energy z / (2 * ε ^ 2))

def physicalRescaling (a ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (a + ε * p.1, 1 + ε * p.2)

theorem profilePhysicalDensity_rescaled (profile : PeriodicSimpleRootProfile)
    {a ε : ℝ} (ha : profile.g a = 0) (hε : ε ≠ 0) (p : ℝ × ℝ) :
    profilePhysicalDensity profile ε (physicalRescaling a ε p) =
      standardGaussianNormalizingConstant 2 * isolatedScaledKernel profile a ε p := by
  unfold profilePhysicalDensity physicalRescaling isolatedScaledKernel
  rw [show (a + ε * p.1, 1 + ε * p.2) =
      isolatedTubeCoordinate a (ε * p.1) (ε * p.2) from rfl]
  rw [isolatedScaled_energy_identity profile ha p]
  have hεsq : ε ^ 2 ≠ 0 := pow_ne_zero _ hε
  field_simp [hεsq]
  simp [isolatedTubeCoordinate]

theorem measurableSet_isolatedScaledWindow (δ ε : ℝ) :
    MeasurableSet (isolatedScaledWindow δ ε) := by
  unfold isolatedScaledWindow
  exact (measurableSet_lt (by fun_prop : Measurable fun p : ℝ × ℝ => |ε * p.1|)
    measurable_const).inter
    (measurableSet_lt (by fun_prop : Measurable fun p : ℝ × ℝ => |ε * p.2|)
      measurable_const)

theorem physicalRescaling_image_window {a δ ε : ℝ} (hε : ε ≠ 0) :
    physicalRescaling a ε '' isolatedScaledWindow δ ε = physicalRootBox a δ := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    change |ε * p.1| < δ ∧ |ε * p.2| < δ at hp
    simpa [physicalRootBox, physicalRescaling] using hp
  · intro hz
    refine ⟨((z.1 - a) / ε, (z.2 - 1) / ε), ?_, ?_⟩
    · change |ε * ((z.1 - a) / ε)| < δ ∧
        |ε * ((z.2 - 1) / ε)| < δ
      rw [mul_div_cancel₀ _ hε, mul_div_cancel₀ _ hε]
      exact hz
    · ext <;> simp [physicalRescaling, mul_div_cancel₀ _ hε]

/-- Exact mass identity in a literal physical root box. This is the missing
Jacobian bridge between rescaled DCT and the original Gaussian-prior
evidence. -/
theorem physicalRootBox_mass_eq_scaled
    (profile : PeriodicSimpleRootProfile) {a δ ε : ℝ}
    (ha : profile.g a = 0) (hε : 0 < ε) :
    (∫ z in physicalRootBox a δ, profilePhysicalDensity profile ε z ∂volume) =
      ε ^ 2 * standardGaussianNormalizingConstant 2 *
        ∫ p : ℝ × ℝ, isolatedScaledDensity profile a δ ε p ∂volume := by
  have hcov := VPSP.P2ProfileIsolatedChangeOfVariables.integralOn_image_isolatedRescaling_eq
    a hε (isolatedScaledWindow δ ε) (measurableSet_isolatedScaledWindow δ ε)
    (profilePhysicalDensity profile ε)
  have hmap : (fun q : ℝ × ℝ =>
      VPSP.P2ProfileIsolatedRescaling.isolatedRescaling a ε q.1 q.2) =
      physicalRescaling a ε := by
    funext q
    rfl
  rw [hmap, physicalRescaling_image_window (ne_of_gt hε)] at hcov
  calc
    (∫ z in physicalRootBox a δ, profilePhysicalDensity profile ε z ∂volume) =
        ε ^ 2 * ∫ p in isolatedScaledWindow δ ε,
          profilePhysicalDensity profile ε (physicalRescaling a ε p) ∂volume := hcov
    _ = ε ^ 2 * ∫ p in isolatedScaledWindow δ ε,
          standardGaussianNormalizingConstant 2 *
            isolatedScaledKernel profile a ε p ∂volume := by
      congr 1
      apply setIntegral_congr_fun (measurableSet_isolatedScaledWindow δ ε)
      intro p _
      exact profilePhysicalDensity_rescaled profile ha (ne_of_gt hε) p
    _ = ε ^ 2 * standardGaussianNormalizingConstant 2 *
          ∫ p in isolatedScaledWindow δ ε,
            isolatedScaledKernel profile a ε p ∂volume := by
      rw [integral_const_mul]
      ring
    _ = ε ^ 2 * standardGaussianNormalizingConstant 2 *
          ∫ p : ℝ × ℝ, isolatedScaledDensity profile a δ ε p ∂volume := by
      congr 1
      unfold isolatedScaledDensity
      exact (integral_indicator (measurableSet_isolatedScaledWindow δ ε)).symm

end
end VPSP.N2ProfileClassIsolatedPhysicalCOV20260927
