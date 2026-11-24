import Research.NoiseSelectedRectification.P2TwoContactLocalization

namespace VPSP.P2TwoContactGaussianQuadraticUpper

open MeasureTheory Set Filter Topology

noncomputable section

/-- The standard Gaussian density is bounded by its value at zero. -/
theorem gaussian_density_le_normalization (x : ℝ) :
    ProbabilityTheory.gaussianPDFReal 0 1 x ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  unfold ProbabilityTheory.gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero]
  apply mul_le_of_le_one_right (by positivity)
  exact Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))

/-- The actual fixed-Gaussian weighted evidence on the quadratic cutoff has
the same `epsilon^(1/2)` upper scale as its unweighted counterpart. -/
theorem gaussian_prior_zero_contact_cutoff_evidence_le {epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    (∫ x : ℝ in Icc (-(1 / 3 : ℝ)) (1 / 3),
      ProbabilityTheory.gaussianPDFReal 0 1 x *
        P2TwoContactLocalization.twoContactLikelihood epsilon x) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ *
        ((epsilon / Real.sqrt (256 / 6561)) ^ ((2 : ℝ)⁻¹) *
          P2HighOrderContactScaling.monomialConstant 2) := by
  let s : Set ℝ := Icc (-(1 / 3 : ℝ)) (1 / 3)
  let C : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hlikeCont : Continuous (P2TwoContactLocalization.twoContactLikelihood epsilon) := by
    unfold P2TwoContactLocalization.twoContactLikelihood
      P2TwoContactLocalization.twoContactEnergy P2TwoContactLocalization.twoContactResidual
    fun_prop
  have hpdfCont : Continuous (ProbabilityTheory.gaussianPDFReal 0 1) := by
    unfold ProbabilityTheory.gaussianPDFReal
    fun_prop
  have hweighted : IntegrableOn (fun x : ℝ =>
      ProbabilityTheory.gaussianPDFReal 0 1 x *
        P2TwoContactLocalization.twoContactLikelihood epsilon x) s := by
    exact (hpdfCont.mul hlikeCont).integrableOn_Icc
  have hscaled : IntegrableOn (fun x : ℝ => C *
      P2TwoContactLocalization.twoContactLikelihood epsilon x) s := by
    exact hlikeCont.const_mul C |>.integrableOn_Icc
  have hpoint : ∀ x ∈ s,
      ProbabilityTheory.gaussianPDFReal 0 1 x *
        P2TwoContactLocalization.twoContactLikelihood epsilon x ≤
          C * P2TwoContactLocalization.twoContactLikelihood epsilon x := by
    intro x _
    exact mul_le_mul_of_nonneg_right (gaussian_density_le_normalization x)
      (Real.exp_nonneg _)
  calc
    (∫ x : ℝ in s, ProbabilityTheory.gaussianPDFReal 0 1 x *
        P2TwoContactLocalization.twoContactLikelihood epsilon x) ≤
        ∫ x : ℝ in s, C * P2TwoContactLocalization.twoContactLikelihood epsilon x :=
      setIntegral_mono_on hweighted hscaled measurableSet_Icc hpoint
    _ = C * (∫ x : ℝ in s, P2TwoContactLocalization.twoContactLikelihood epsilon x) := by
      rw [← MeasureTheory.integral_const_mul]
    _ ≤ C * ((epsilon / Real.sqrt (256 / 6561)) ^ ((2 : ℝ)⁻¹) *
          P2HighOrderContactScaling.monomialConstant 2) := by
      apply mul_le_mul_of_nonneg_left
        (P2TwoContactLocalization.zero_contact_cutoff_mass_le hepsilon)
      dsimp [C]
      positivity

end
end VPSP.P2TwoContactGaussianQuadraticUpper

#print axioms VPSP.P2TwoContactGaussianQuadraticUpper.gaussian_density_le_normalization
#print axioms VPSP.P2TwoContactGaussianQuadraticUpper.gaussian_prior_zero_contact_cutoff_evidence_le
