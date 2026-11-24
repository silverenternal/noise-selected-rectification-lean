import Research.NoiseSelectedRectification.P2TwoContactExteriorRatio

/-!
# Literal three-region decomposition for the two-contact Gaussian evidence

The two fixed contact cutoffs and their literal complement form a measurable,
disjoint partition of the real line.  This module records the exact weighted
Gaussian evidence identity needed to apply the local ratio estimates from
`P2TwoContactExteriorRatio` to the actual normalized evidence.
-/

namespace VPSP.P2TwoContactThreeRegionDecomposition

open MeasureTheory Set Filter Topology

noncomputable section

open VPSP.P2TwoContactLocalization
open VPSP.P2TwoContactExteriorRatio

def twoContactGaussianDensity (epsilon x : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal 0 1 x * twoContactLikelihood epsilon x

def quadraticCutoff : Set ℝ := Icc (-(1 / 3 : ℝ)) (1 / 3)

def quarticCutoff : Set ℝ := Icc (2 / 3 : ℝ) (4 / 3)

def quadraticCutoffEvidence (epsilon : ℝ) : ℝ :=
  ∫ x : ℝ in quadraticCutoff, twoContactGaussianDensity epsilon x

def totalEvidence (epsilon : ℝ) : ℝ :=
  ∫ x : ℝ, twoContactGaussianDensity epsilon x

theorem continuous_twoContactLikelihood (epsilon : ℝ) :
    Continuous (twoContactLikelihood epsilon) := by
  unfold twoContactLikelihood twoContactEnergy twoContactResidual
  fun_prop

theorem twoContactLikelihood_nonneg (epsilon x : ℝ) :
    0 ≤ twoContactLikelihood epsilon x := by
  unfold twoContactLikelihood
  exact Real.exp_nonneg _

theorem twoContactLikelihood_le_one (epsilon x : ℝ) :
    twoContactLikelihood epsilon x ≤ 1 := by
  unfold twoContactLikelihood
  exact Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

theorem integrable_twoContactGaussianDensity (epsilon : ℝ) :
    Integrable (twoContactGaussianDensity epsilon) := by
  have hpdf : Integrable (ProbabilityTheory.gaussianPDFReal 0 1) :=
    ProbabilityTheory.integrable_gaussianPDFReal 0 1
  apply hpdf.mono'
    ((ProbabilityTheory.measurable_gaussianPDFReal 0 1).mul
      (continuous_twoContactLikelihood epsilon).measurable).aestronglyMeasurable
  filter_upwards with x
  change ‖ProbabilityTheory.gaussianPDFReal 0 1 x * twoContactLikelihood epsilon x‖ ≤
    ProbabilityTheory.gaussianPDFReal 0 1 x
  rw [norm_mul, Real.norm_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _),
    Real.norm_of_nonneg (twoContactLikelihood_nonneg epsilon x)]
  exact mul_le_of_le_one_right (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)
    (twoContactLikelihood_le_one epsilon x)

theorem standard_contact_cutoffs_disjoint : Disjoint quadraticCutoff quarticCutoff := by
  exact standard_contact_neighborhoods_disjoint

theorem measurableSet_quadraticCutoff : MeasurableSet quadraticCutoff := by
  exact measurableSet_Icc

theorem measurableSet_quarticCutoff : MeasurableSet quarticCutoff := by
  exact measurableSet_Icc

theorem quadraticCutoff_union_quarticCutoff_compl_eq_univ :
    (quadraticCutoff ∪ quarticCutoff) ∪ (quadraticCutoff ∪ quarticCutoff)ᶜ = univ := by
  exact union_compl_self _

/-- Exact decomposition of the actual fixed-Gaussian evidence into the
quadratic cutoff, quartic cutoff, and the literal exterior. -/
theorem totalEvidence_eq_quadratic_add_quartic_add_exterior (epsilon : ℝ) :
    totalEvidence epsilon =
      quadraticCutoffEvidence epsilon + quarticCutoffEvidence epsilon + exteriorEvidence epsilon := by
  let density := twoContactGaussianDensity epsilon
  let allocation : Set ℝ := quadraticCutoff ∪ quarticCutoff
  have hdisjoint : Disjoint quadraticCutoff quarticCutoff := standard_contact_cutoffs_disjoint
  have hquartic_measurable : MeasurableSet quarticCutoff := measurableSet_quarticCutoff
  have hallocation_measurable : MeasurableSet allocation :=
    measurableSet_quadraticCutoff.union hquartic_measurable
  have hdensity : Integrable density := integrable_twoContactGaussianDensity epsilon
  have hsplit := MeasureTheory.setIntegral_union hdisjoint hquartic_measurable
    hdensity.integrableOn hdensity.integrableOn
  have hcomplement := MeasureTheory.integral_add_compl hallocation_measurable hdensity
  change (∫ x : ℝ, density x) =
    (∫ x : ℝ in quadraticCutoff, density x) +
      (∫ x : ℝ in quarticCutoff, density x) +
      ∫ x : ℝ in (quadraticCutoff ∪ quarticCutoff)ᶜ, density x
  calc
    (∫ x : ℝ, density x) =
        (∫ x : ℝ in allocation, density x) + ∫ x : ℝ in allocationᶜ, density x :=
      hcomplement.symm
    _ = (∫ x : ℝ in quadraticCutoff, density x) +
        (∫ x : ℝ in quarticCutoff, density x) + ∫ x : ℝ in allocationᶜ, density x := by
      rw [show allocation = quadraticCutoff ∪ quarticCutoff by rfl, hsplit]

end

end VPSP.P2TwoContactThreeRegionDecomposition

#print axioms VPSP.P2TwoContactThreeRegionDecomposition.integrable_twoContactGaussianDensity
#print axioms VPSP.P2TwoContactThreeRegionDecomposition.totalEvidence_eq_quadratic_add_quartic_add_exterior
