import Research.NoiseSelectedRectification.R7PhysicalNormalizerPhaseBridge20260918
import Research.NoiseSelectedRectification.R7SquareSignJointLawTransport20260923
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Literal scalar R7 physical posterior objects

This module finally names the exact `(x,y)` raw density and the actual
square/sign/normal coordinate of the scalar R7 manuscript family.  It proves
only their measurability and pointwise positivity.  It does not assert a
product-measure normalizer identity, posterior normalization, or a weighted
pushforward; those are the next Fubini/COV obligations.
-/

namespace VPSP.R7ScalarPhysicalPosteriorObjects20260923
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
open VPSP.R7LogTailScalarGaussianNormalizer
open VPSP.R7LogTailScalarPhaseFactorization
open VPSP.R7PhysicalNormalizerPhaseBridge20260918
noncomputable section

/-- The Gaussian-product raw density from the active scalar R7 manuscript. -/
def scalarPhysicalRawDensity (L beta : ℝ) (z : ℝ × ℝ) : ℝ :=
 scalarStandardGaussianDensity z.1 * scalarStandardGaussianDensity z.2 *
 scalarLogTailFibreLikelihood (scalarPolynomialPhaseCoefficient beta z.1) (Real.exp (-L)) z.2

/-- The literal square/sign and rescaled normal coordinate of that density. -/
def scalarPhysicalCoordinate (L beta : ℝ) (z : ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
 ((z.1^2, Real.sign z.1), scalarPolynomialPhaseCoefficient beta z.1 * z.2 / Real.exp (-L))

theorem measurable_scalarPhysicalRawDensity (L beta : ℝ) : Measurable (scalarPhysicalRawDensity L beta) := by
  unfold scalarPhysicalRawDensity scalarStandardGaussianDensity scalarLogTailFibreLikelihood scalarPolynomialPhaseCoefficient
  fun_prop

theorem measurable_scalarPhysicalCoordinate (L beta : ℝ) : Measurable (scalarPhysicalCoordinate L beta) := by
  unfold scalarPhysicalCoordinate
  apply Measurable.prodMk
  · exact Measurable.prodMk (measurable_fst.pow measurable_const)
      (VPSP.R7SquareSignJointLawTransport20260923.measurable_real_sign.comp measurable_fst)
  · unfold scalarPolynomialPhaseCoefficient
    fun_prop

/-- The literal ambient Lebesgue reference for the manuscript's `(x,y)` pair. -/
def scalarPhysicalReferenceMeasure : Measure (ℝ × ℝ) := volume.prod volume

/-- The raw physical posterior measure.  It is deliberately unnormalised until
its finite positive mass is proved against the iterated scalar normalizer. -/
def scalarPhysicalRawMeasure (L beta : ℝ) : Measure (ℝ × ℝ) :=
  scalarPhysicalReferenceMeasure.withDensity
    (fun z => ENNReal.ofReal (scalarPhysicalRawDensity L beta z))

/-- The independent standard-Gaussian prior on the literal `(x,y)` space. -/
def scalarPhysicalGaussianPrior : Measure (ℝ × ℝ) :=
  (gaussianReal 0 1).prod (gaussianReal 0 1)

/-- The likelihood factor as an extended-nonnegative density against that
probability prior. -/
def scalarPhysicalLikelihoodWeight (L beta : ℝ) (z : ℝ × ℝ) : ENNReal :=
  ENNReal.ofReal (scalarLogTailFibreLikelihood
    (scalarPolynomialPhaseCoefficient beta z.1) (Real.exp (-L)) z.2)

/-- The same raw posterior represented as a likelihood tilt of its Gaussian
prior.  Equality with `scalarPhysicalRawMeasure` remains a density/Fubini
obligation and is not asserted here. -/
def scalarPhysicalPosteriorRawMeasure (L beta : ℝ) : Measure (ℝ × ℝ) :=
  scalarPhysicalGaussianPrior.withDensity (scalarPhysicalLikelihoodWeight L beta)

/-- The literal Gaussian prior is exactly the product-Lebesgue measure with
the two scalar Gaussian density factors. -/
theorem scalarPhysicalGaussianPrior_eq_reference_withDensity :
    scalarPhysicalGaussianPrior = scalarPhysicalReferenceMeasure.withDensity
      (fun z => ENNReal.ofReal
        (scalarStandardGaussianDensity z.1 * scalarStandardGaussianDensity z.2)) := by
  rw [scalarPhysicalGaussianPrior, gaussianReal_of_var_ne_zero 0 one_ne_zero]
  rw [prod_withDensity]
  · unfold scalarPhysicalReferenceMeasure
    rw [← Measure.volume_eq_prod]
    congr 1
    funext z
    unfold scalarStandardGaussianDensity gaussianPDF
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 z.1)]
    congr 1
    simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
    ring
  · fun_prop
  · fun_prop

/-- The physical likelihood weight is measurable. -/
theorem measurable_scalarPhysicalLikelihoodWeight (L beta : ℝ) :
    Measurable (scalarPhysicalLikelihoodWeight L beta) := by
  unfold scalarPhysicalLikelihoodWeight scalarLogTailFibreLikelihood
    scalarPolynomialPhaseCoefficient
  fun_prop

/-- The likelihood is bounded by one at every physical point. -/
theorem scalarPhysicalLikelihoodWeight_le_one (L beta : ℝ) (z : ℝ × ℝ) :
    scalarPhysicalLikelihoodWeight L beta z ≤ 1 := by
  unfold scalarPhysicalLikelihoodWeight scalarLogTailFibreLikelihood
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_one_iff.mpr
  have h : 0 ≤ (scalarPolynomialPhaseCoefficient beta z.1 / Real.exp (-L)) ^ 2 * z.2 ^ 2 :=
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) (by norm_num)

/-- The Gaussian-prior likelihood tilt equals the literal raw density measure
against product Lebesgue measure.  This is the first non-conditional bridge
between the manuscript physical law and its measure representation. -/
theorem scalarPhysicalPosteriorRawMeasure_eq_scalarPhysicalRawMeasure
    (L beta : ℝ) :
    scalarPhysicalPosteriorRawMeasure L beta = scalarPhysicalRawMeasure L beta := by
  rw [scalarPhysicalPosteriorRawMeasure,
    scalarPhysicalGaussianPrior_eq_reference_withDensity]
  rw [← withDensity_mul scalarPhysicalReferenceMeasure]
  · unfold scalarPhysicalRawMeasure scalarPhysicalRawDensity
      scalarPhysicalLikelihoodWeight
    congr 1
    funext z
    simp only [Pi.mul_apply]
    have hbase : 0 ≤ scalarStandardGaussianDensity z.1 * scalarStandardGaussianDensity z.2 := by
      unfold scalarStandardGaussianDensity
      positivity
    rw [← ENNReal.ofReal_mul hbase]
  · unfold scalarStandardGaussianDensity
    fun_prop
  · exact measurable_scalarPhysicalLikelihoodWeight L beta

/-- The real-valued likelihood behind the ENNReal tilt is measurable. -/
theorem measurable_scalarPhysicalLikelihoodReal (L beta : ℝ) :
    Measurable (fun z : ℝ × ℝ => scalarLogTailFibreLikelihood
      (scalarPolynomialPhaseCoefficient beta z.1) (Real.exp (-L)) z.2) := by
  unfold scalarLogTailFibreLikelihood scalarPolynomialPhaseCoefficient
  fun_prop

/-- The real-valued likelihood is nonnegative. -/
theorem scalarPhysicalLikelihoodReal_nonneg (L beta : ℝ) (z : ℝ × ℝ) :
    0 ≤ scalarLogTailFibreLikelihood
      (scalarPolynomialPhaseCoefficient beta z.1) (Real.exp (-L)) z.2 := by
  unfold scalarLogTailFibreLikelihood
  positivity

/-- The literal Gaussian-prior likelihood tilt has finite total mass. -/
theorem scalarPhysicalPosteriorRawMeasure_isFinite (L beta : ℝ) :
    IsFiniteMeasure (scalarPhysicalPosteriorRawMeasure L beta) := by
  unfold scalarPhysicalPosteriorRawMeasure scalarPhysicalLikelihoodWeight
  apply isFiniteMeasure_withDensity_ofReal
  letI : IsProbabilityMeasure (scalarPhysicalGaussianPrior) := by
    unfold scalarPhysicalGaussianPrior
    infer_instance
  letI : IsFiniteMeasure (scalarPhysicalGaussianPrior) :=
    ⟨by rw [IsProbabilityMeasure.measure_univ]; exact ENNReal.one_lt_top⟩
  apply (Integrable.of_bound
    (measurable_scalarPhysicalLikelihoodReal L beta).aestronglyMeasurable 1
    (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]
      rw [abs_of_nonneg (scalarPhysicalLikelihoodReal_nonneg L beta z)]
      apply Real.exp_le_one_iff.mpr
      have h : 0 ≤ (scalarPolynomialPhaseCoefficient beta z.1 / Real.exp (-L)) ^ 2 * z.2 ^ 2 :=
        mul_nonneg (sq_nonneg _) (sq_nonneg _)
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) (by norm_num))).hasFiniteIntegral

/-- The literal product-Lebesgue raw measure has finite total mass. -/
theorem scalarPhysicalRawMeasure_isFinite (L beta : ℝ) :
    IsFiniteMeasure (scalarPhysicalRawMeasure L beta) := by
  rw [← scalarPhysicalPosteriorRawMeasure_eq_scalarPhysicalRawMeasure L beta]
  exact scalarPhysicalPosteriorRawMeasure_isFinite L beta

/-- The literal raw density is integrable against product Lebesgue measure. -/
theorem integrable_scalarPhysicalRawDensity (L beta : ℝ) :
    Integrable (scalarPhysicalRawDensity L beta) scalarPhysicalReferenceMeasure := by
  have hfinite := scalarPhysicalRawMeasure_isFinite L beta
  have hlt : ∫⁻ z, ENNReal.ofReal ‖scalarPhysicalRawDensity L beta z‖
      ∂scalarPhysicalReferenceMeasure < ∞ := by
    calc
      ∫⁻ z, ENNReal.ofReal ‖scalarPhysicalRawDensity L beta z‖
          ∂scalarPhysicalReferenceMeasure =
          scalarPhysicalRawMeasure L beta Set.univ := by
        unfold scalarPhysicalRawMeasure
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        apply lintegral_congr
        intro z
        rw [Real.norm_eq_abs, abs_of_nonneg (by
          unfold scalarPhysicalRawDensity scalarStandardGaussianDensity scalarLogTailFibreLikelihood
          positivity)]
      _ < ∞ := hfinite.measure_univ_lt_top
  exact ⟨(measurable_scalarPhysicalRawDensity L beta).aestronglyMeasurable,
    (hasFiniteIntegral_iff_norm _).2 hlt⟩

/-- Tonelli/Fubini identifies the literal two-dimensional raw-density integral
with the manuscript's iterated physical normalizer. -/
theorem integral_scalarPhysicalRawDensity_eq_iterated (L beta : ℝ) :
    ∫ z, scalarPhysicalRawDensity L beta z ∂scalarPhysicalReferenceMeasure =
      scalarPhysicalIteratedNormalizer L beta := by
  unfold scalarPhysicalReferenceMeasure scalarPhysicalIteratedNormalizer
  rw [integral_prod _ (integrable_scalarPhysicalRawDensity L beta)]
  unfold scalarPhysicalRawDensity
  apply integral_congr_ae
  filter_upwards [] with x
  rw [← integral_const_mul]
  congr 1
  funext y
  ring

/-- The physical iterated normalizer is strictly positive. -/
theorem scalarPhysicalIteratedNormalizer_pos (L beta : ℝ) :
    0 < scalarPhysicalIteratedNormalizer L beta := by
  rw [← integral_scalarPhysicalRawDensity_eq_iterated]
  change 0 < ∫ z, scalarPhysicalRawDensity L beta z ∂(volume.prod volume)
  apply integral_pos_of_integrable_nonneg_nonzero (x := (0, 0))
  · have hpow : Continuous (fun z : ℝ × ℝ => (1 + z.1 ^ 2) ^ beta) := by
      rw [show (fun z : ℝ × ℝ => (1 + z.1 ^ 2) ^ beta) =
        (fun z => Real.exp (Real.log (1 + z.1 ^ 2) * beta)) by
          funext z
          rw [Real.rpow_def_of_pos (by positivity)]]
      apply Real.continuous_exp.comp
      apply Continuous.mul
      · exact (continuous_const.add (continuous_fst.pow 2)).log
          (by intro z; exact ne_of_gt (by dsimp; positivity))
      · exact continuous_const
    unfold scalarPhysicalRawDensity scalarStandardGaussianDensity
      scalarLogTailFibreLikelihood scalarPolynomialPhaseCoefficient
    fun_prop
  · exact integrable_scalarPhysicalRawDensity L beta
  · intro z
    unfold scalarPhysicalRawDensity scalarStandardGaussianDensity
      scalarLogTailFibreLikelihood
    positivity
  · unfold scalarPhysicalRawDensity scalarStandardGaussianDensity
      scalarLogTailFibreLikelihood
    positivity

/-- The normalized literal physical posterior density against product Lebesgue. -/
def scalarPhysicalPosteriorDensity (L beta : ℝ) (z : ℝ × ℝ) : ℝ :=
  scalarPhysicalRawDensity L beta z / scalarPhysicalIteratedNormalizer L beta

/-- The normalized physical posterior density has unit mass. -/
theorem integral_scalarPhysicalPosteriorDensity_eq_one (L beta : ℝ) :
    ∫ z, scalarPhysicalPosteriorDensity L beta z ∂scalarPhysicalReferenceMeasure = 1 := by
  unfold scalarPhysicalPosteriorDensity
  rw [integral_div, integral_scalarPhysicalRawDensity_eq_iterated]
  exact div_self (ne_of_gt (scalarPhysicalIteratedNormalizer_pos L beta))

/-- The normalized physical posterior density is pointwise nonnegative. -/
theorem scalarPhysicalPosteriorDensity_nonneg (L beta : ℝ) (z : ℝ × ℝ) :
    0 ≤ scalarPhysicalPosteriorDensity L beta z := by
  unfold scalarPhysicalPosteriorDensity
  exact div_nonneg (by
    unfold scalarPhysicalRawDensity scalarStandardGaussianDensity scalarLogTailFibreLikelihood
    positivity) (scalarPhysicalIteratedNormalizer_pos L beta).le

/-- The source zero fibre, later separated from the two nonzero square branches. -/
def scalarPhysicalZeroXFibre : Set (ℝ × ℝ) := {z | z.1 = 0}

theorem measurableSet_scalarPhysicalZeroXFibre :
    MeasurableSet scalarPhysicalZeroXFibre := by
  exact MeasurableSet.preimage (measurableSet_singleton 0) measurable_fst

/-- The zero `x` fibre has product-Lebesgue measure zero despite its unbounded
`y` section. -/
theorem volume_prod_scalarPhysicalZeroXFibre :
    (volume.prod volume) scalarPhysicalZeroXFibre = 0 := by
  apply Measure.measure_prod_null_of_ae_null measurableSet_scalarPhysicalZeroXFibre
  apply (ae_iff.mpr ?_)
  change volume {x : ℝ | ¬ volume (Prod.mk x ⁻¹' scalarPhysicalZeroXFibre) = 0} = 0
  exact measure_mono_null
    (show {x : ℝ | ¬ volume (Prod.mk x ⁻¹' scalarPhysicalZeroXFibre) = 0} ⊆ {0} by
      intro x hx
      simp only [mem_setOf_eq, mem_singleton_iff] at hx ⊢
      by_contra hne
      have hempty : Prod.mk x ⁻¹' scalarPhysicalZeroXFibre = ∅ := by
        ext y
        simp [scalarPhysicalZeroXFibre, hne]
      simp [hempty] at hx) Real.volume_singleton

/-- The unnormalised raw physical law assigns zero mass to the square-map
branch point. -/
theorem scalarPhysicalRawMeasure_zeroXFibre (L beta : ℝ) :
    scalarPhysicalRawMeasure L beta scalarPhysicalZeroXFibre = 0 := by
  unfold scalarPhysicalRawMeasure scalarPhysicalReferenceMeasure
  exact (withDensity_absolutelyContinuous (volume.prod volume) _)
    volume_prod_scalarPhysicalZeroXFibre

/-- The probability measure defined by the normalized physical density. -/
def scalarPhysicalPosteriorMeasure (L beta : ℝ) : Measure (ℝ × ℝ) :=
  (volume.prod volume).withDensity
    (fun z => ENNReal.ofReal (scalarPhysicalPosteriorDensity L beta z))

/-- The normalized physical law also assigns zero mass to the square-map
branch point. -/
theorem scalarPhysicalPosteriorMeasure_zeroXFibre (L beta : ℝ) :
    scalarPhysicalPosteriorMeasure L beta scalarPhysicalZeroXFibre = 0 := by
  unfold scalarPhysicalPosteriorMeasure
  exact (withDensity_absolutelyContinuous (volume.prod volume) _)
    volume_prod_scalarPhysicalZeroXFibre

/-- The density used by the literal raw physical measure is measurable. -/
theorem aemeasurable_scalarPhysicalRawWeight (L beta : ℝ) :
    AEMeasurable (fun z => ENNReal.ofReal (scalarPhysicalRawDensity L beta z))
      scalarPhysicalReferenceMeasure := by
  exact (measurable_scalarPhysicalRawDensity L beta).aemeasurable.ennreal_ofReal

/-- Every literal factor in the raw R7 density is strictly positive.  This is
only a pointwise fact; finiteness and the product-measure mass identity remain
the next Fubini/COV obligation. -/
theorem scalarPhysicalRawDensity_pos (L beta : ℝ) (z : ℝ × ℝ) :
    0 < scalarPhysicalRawDensity L beta z := by
  unfold scalarPhysicalRawDensity scalarStandardGaussianDensity
    scalarLogTailFibreLikelihood
  positivity

/-- A positive scalar normal-coordinate rescaling carries Lebesgue integral
with its reciprocal Jacobian.  This is the `y`-coordinate COV atom needed
after a nonzero square/sign branch has fixed its positive coefficient. -/
theorem integral_comp_normalRescale (h : ℝ → ℝ) {a eps : ℝ}
    (ha : 0 < a) (heps : 0 < eps) :
    (∫ y : ℝ, h (a * y / eps)) = (eps / a) * ∫ u : ℝ, h u := by
  have hcov := Measure.integral_comp_mul_left h (a / eps)
  have hscale : ∀ y : ℝ, a * y / eps = (a / eps) * y := by
    intro y
    field_simp
  rw [show (fun y : ℝ => h (a * y / eps)) = fun y => h ((a / eps) * y) by
    funext y
    rw [hscale]]
  rw [hcov]
  congr 1
  rw [abs_inv, abs_of_pos (div_pos ha heps)]
  field_simp

/-- The preceding rescaling atom instantiated at the literal scalar R7
normal coefficient. -/
theorem integral_comp_scalarPhysicalNormalCoordinate (h : ℝ → ℝ)
    (L beta x : ℝ) :
    (∫ y : ℝ,
      h (scalarPolynomialPhaseCoefficient beta x * y / Real.exp (-L))) =
      (Real.exp (-L) / scalarPolynomialPhaseCoefficient beta x) * ∫ u : ℝ, h u := by
  exact integral_comp_normalRescale h (by
    unfold scalarPolynomialPhaseCoefficient
    positivity) (Real.exp_pos _)

/-- The positive normal-coordinate substitution transports an arbitrary
fibre weight as well as the observable.  This is the fixed-`x` joint-density
COV atom: no independence of the fibre weight is assumed. -/
theorem integral_comp_normalRescale_mul (h k : ℝ → ℝ) {a eps : ℝ}
    (ha : 0 < a) (heps : 0 < eps) :
    (∫ y : ℝ, h (a * y / eps) * k y) =
      (eps / a) * ∫ u : ℝ, h u * k (eps / a * u) := by
  have hbase := integral_comp_normalRescale
    (fun u : ℝ => h u * k (eps / a * u)) ha heps
  rw [← hbase]
  apply integral_congr_ae
  filter_upwards [] with y
  congr 2
  field_simp

/-- The preceding weighted substitution instantiated at the literal R7
Gaussian-prior times likelihood fibre. -/
theorem integral_comp_scalarPhysicalNormalCoordinate_mul (h : ℝ → ℝ)
    (L beta x : ℝ) :
    (∫ y : ℝ,
      h (scalarPolynomialPhaseCoefficient beta x * y / Real.exp (-L)) *
        (scalarStandardGaussianDensity y * scalarLogTailFibreLikelihood
          (scalarPolynomialPhaseCoefficient beta x) (Real.exp (-L)) y)) =
      (Real.exp (-L) / scalarPolynomialPhaseCoefficient beta x) *
        ∫ u : ℝ, h u *
          (scalarStandardGaussianDensity
            (Real.exp (-L) / scalarPolynomialPhaseCoefficient beta x * u) *
          scalarLogTailFibreLikelihood (scalarPolynomialPhaseCoefficient beta x)
            (Real.exp (-L))
            (Real.exp (-L) / scalarPolynomialPhaseCoefficient beta x * u)) := by
  exact integral_comp_normalRescale_mul h
    (fun y => scalarStandardGaussianDensity y * scalarLogTailFibreLikelihood
      (scalarPolynomialPhaseCoefficient beta x) (Real.exp (-L)) y)
    (by
      unfold scalarPolynomialPhaseCoefficient
      positivity) (Real.exp_pos _)

/-- The literal density in the rescaled R7 normal coordinate, including its
reciprocal Jacobian. -/
def scalarPhysicalNormalCoordinateKernel (L beta x u : ℝ) : ℝ :=
  (Real.exp (-L) / scalarPolynomialPhaseCoefficient beta x) *
    (scalarStandardGaussianDensity
      (Real.exp (-L) / scalarPolynomialPhaseCoefficient beta x * u) *
    scalarLogTailFibreLikelihood (scalarPolynomialPhaseCoefficient beta x)
      (Real.exp (-L))
      (Real.exp (-L) / scalarPolynomialPhaseCoefficient beta x * u))

/-- Explicit Gaussian form of the literal rescaled normal kernel. -/
theorem scalarPhysicalNormalCoordinateKernel_eq_exp (L beta x u : ℝ) :
    scalarPhysicalNormalCoordinateKernel L beta x u =
      (Real.exp (-L) / scalarPolynomialPhaseCoefficient beta x) /
        Real.sqrt (2 * Real.pi) *
      Real.exp (-(((Real.exp (-L) / scalarPolynomialPhaseCoefficient beta x) ^ 2 + 1) * u ^ 2) / 2) := by
  unfold scalarPhysicalNormalCoordinateKernel scalarStandardGaussianDensity
    scalarLogTailFibreLikelihood
  have ha : scalarPolynomialPhaseCoefficient beta x ≠ 0 := by
    unfold scalarPolynomialPhaseCoefficient
    positivity
  have he : Real.exp (-L) ≠ 0 := ne_of_gt (Real.exp_pos _)
  rw [show Real.exp (-L) / scalarPolynomialPhaseCoefficient beta x *
      (Real.exp (-(Real.exp (-L) / scalarPolynomialPhaseCoefficient beta x * u) ^ 2 / 2) /
        Real.sqrt (2 * Real.pi) *
        Real.exp (-((scalarPolynomialPhaseCoefficient beta x / Real.exp (-L)) ^ 2 *
          (Real.exp (-L) / scalarPolynomialPhaseCoefficient beta x * u) ^ 2) / 2)) =
      Real.exp (-L) / scalarPolynomialPhaseCoefficient beta x /
        Real.sqrt (2 * Real.pi) *
        (Real.exp (-(Real.exp (-L) / scalarPolynomialPhaseCoefficient beta x * u) ^ 2 / 2) *
        Real.exp (-((scalarPolynomialPhaseCoefficient beta x / Real.exp (-L)) ^ 2 *
          (Real.exp (-L) / scalarPolynomialPhaseCoefficient beta x * u) ^ 2) / 2)) by ring]
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring_nf
end
end VPSP.R7ScalarPhysicalPosteriorObjects20260923

#print axioms VPSP.R7ScalarPhysicalPosteriorObjects20260923.measurable_scalarPhysicalRawDensity
#print axioms VPSP.R7ScalarPhysicalPosteriorObjects20260923.measurable_scalarPhysicalCoordinate
#print axioms VPSP.R7ScalarPhysicalPosteriorObjects20260923.scalarPhysicalGaussianPrior_eq_reference_withDensity
#print axioms VPSP.R7ScalarPhysicalPosteriorObjects20260923.scalarPhysicalPosteriorRawMeasure_eq_scalarPhysicalRawMeasure
#print axioms VPSP.R7ScalarPhysicalPosteriorObjects20260923.scalarPhysicalLikelihoodWeight_le_one
#print axioms VPSP.R7ScalarPhysicalPosteriorObjects20260923.scalarPhysicalPosteriorRawMeasure_isFinite
#print axioms VPSP.R7ScalarPhysicalPosteriorObjects20260923.scalarPhysicalRawMeasure_isFinite
#print axioms VPSP.R7ScalarPhysicalPosteriorObjects20260923.integrable_scalarPhysicalRawDensity
#print axioms VPSP.R7ScalarPhysicalPosteriorObjects20260923.integral_scalarPhysicalRawDensity_eq_iterated
#print axioms VPSP.R7ScalarPhysicalPosteriorObjects20260923.scalarPhysicalIteratedNormalizer_pos
#print axioms VPSP.R7ScalarPhysicalPosteriorObjects20260923.integral_scalarPhysicalPosteriorDensity_eq_one
#print axioms VPSP.R7ScalarPhysicalPosteriorObjects20260923.scalarPhysicalPosteriorDensity_nonneg
#print axioms VPSP.R7ScalarPhysicalPosteriorObjects20260923.volume_prod_scalarPhysicalZeroXFibre
#print axioms VPSP.R7ScalarPhysicalPosteriorObjects20260923.scalarPhysicalRawMeasure_zeroXFibre
#print axioms VPSP.R7ScalarPhysicalPosteriorObjects20260923.scalarPhysicalPosteriorMeasure_zeroXFibre
#print axioms VPSP.R7ScalarPhysicalPosteriorObjects20260923.measurable_scalarPhysicalLikelihoodWeight
#print axioms VPSP.R7ScalarPhysicalPosteriorObjects20260923.aemeasurable_scalarPhysicalRawWeight
#print axioms VPSP.R7ScalarPhysicalPosteriorObjects20260923.scalarPhysicalRawDensity_pos
#print axioms VPSP.R7ScalarPhysicalPosteriorObjects20260923.integral_comp_normalRescale
#print axioms VPSP.R7ScalarPhysicalPosteriorObjects20260923.integral_comp_scalarPhysicalNormalCoordinate
#print axioms VPSP.R7ScalarPhysicalPosteriorObjects20260923.integral_comp_normalRescale_mul
#print axioms VPSP.R7ScalarPhysicalPosteriorObjects20260923.integral_comp_scalarPhysicalNormalCoordinate_mul
#print axioms VPSP.R7ScalarPhysicalPosteriorObjects20260923.scalarPhysicalNormalCoordinateKernel_eq_exp
