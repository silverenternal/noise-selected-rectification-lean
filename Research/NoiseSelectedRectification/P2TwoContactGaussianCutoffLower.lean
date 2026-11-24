import Research.NoiseSelectedRectification.P2TwoContactLocalization

namespace VPSP.P2TwoContactGaussianCutoffLower

open MeasureTheory Set Filter Topology

noncomputable section

open VPSP.P2TwoContactLocalization

/-- The quartic-contact cutoff has a genuine lower bound under the fixed
normalized Gaussian prior.  This is the weighted counterpart of
`one_contact_cutoff_mass_lower`: the Gaussian density is uniformly positive
on the fixed cutoff, so it preserves the `epsilon^(1/4)` local scale. -/
theorem gaussian_one_contact_cutoff_mass_lower {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (hepsilonSmall : epsilon ≤ 1 / 81) :
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(8 / 9 : ℝ)) *
        (2 * Real.exp (-(256 / 81 : ℝ) / 2) * epsilon ^ ((4 : ℝ)⁻¹)) ≤
      ∫ x : ℝ in Icc (2 / 3 : ℝ) (4 / 3),
        ProbabilityTheory.gaussianPDFReal 0 1 x * twoContactLikelihood epsilon x := by
  let cutoff : Set ℝ := Icc (2 / 3 : ℝ) (4 / 3)
  let densityFloor : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(8 / 9 : ℝ))
  let likelihood := twoContactLikelihood epsilon
  have hlikeCont : Continuous likelihood := by
    unfold likelihood twoContactLikelihood twoContactEnergy twoContactResidual
    fun_prop
  have hlike_le_one (x : ℝ) : likelihood x ≤ 1 := by
    unfold likelihood twoContactLikelihood
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hweighted : Integrable (fun x : ℝ =>
      ProbabilityTheory.gaussianPDFReal 0 1 x * likelihood x) := by
    have hpdf : Integrable (ProbabilityTheory.gaussianPDFReal 0 1) :=
      ProbabilityTheory.integrable_gaussianPDFReal 0 1
    apply hpdf.mono'
      ((ProbabilityTheory.measurable_gaussianPDFReal 0 1).mul hlikeCont.measurable).aestronglyMeasurable
    filter_upwards with x
    change ‖ProbabilityTheory.gaussianPDFReal 0 1 x * likelihood x‖ ≤
      ProbabilityTheory.gaussianPDFReal 0 1 x
    rw [norm_mul, Real.norm_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _),
      Real.norm_of_nonneg (by unfold likelihood twoContactLikelihood; exact Real.exp_nonneg _)]
    exact mul_le_of_le_one_right (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _) (hlike_le_one x)
  have hplain : IntegrableOn likelihood cutoff := hlikeCont.integrableOn_Icc
  have hfloor_nonneg : 0 ≤ densityFloor := mul_nonneg (by positivity) (Real.exp_nonneg _)
  have hfloor : ∀ x ∈ cutoff, densityFloor ≤ ProbabilityTheory.gaussianPDFReal 0 1 x := by
    intro x hx
    exact gaussian_density_lower_on_one_cutoff hx
  have hpoint : ∀ x ∈ cutoff, densityFloor * likelihood x ≤
      ProbabilityTheory.gaussianPDFReal 0 1 x * likelihood x := by
    intro x hx
    exact mul_le_mul_of_nonneg_right (hfloor x hx)
      (by unfold likelihood twoContactLikelihood; exact Real.exp_nonneg _)
  have hweighted_lower : densityFloor *
      (∫ x : ℝ in cutoff, likelihood x) ≤
      ∫ x : ℝ in cutoff, ProbabilityTheory.gaussianPDFReal 0 1 x * likelihood x := by
    calc
      densityFloor * (∫ x : ℝ in cutoff, likelihood x) =
          ∫ x : ℝ in cutoff, densityFloor * likelihood x := by
        rw [MeasureTheory.integral_const_mul]
      _ ≤ ∫ x : ℝ in cutoff, ProbabilityTheory.gaussianPDFReal 0 1 x * likelihood x :=
        setIntegral_mono_on (hplain.const_mul densityFloor) hweighted.integrableOn measurableSet_Icc hpoint
  have hlocal := one_contact_cutoff_mass_lower hepsilon hepsilonSmall
  calc
    densityFloor * (2 * Real.exp (-(256 / 81 : ℝ) / 2) * epsilon ^ ((4 : ℝ)⁻¹)) ≤
        densityFloor * (∫ x : ℝ in cutoff, likelihood x) :=
      mul_le_mul_of_nonneg_left hlocal hfloor_nonneg
    _ ≤ ∫ x : ℝ in cutoff, ProbabilityTheory.gaussianPDFReal 0 1 x * likelihood x := hweighted_lower

end
end VPSP.P2TwoContactGaussianCutoffLower

#print axioms VPSP.P2TwoContactGaussianCutoffLower.gaussian_one_contact_cutoff_mass_lower
