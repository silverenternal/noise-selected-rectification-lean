import Research.NoiseSelectedRectification.N1AffineLiveScalarNormalizerMiddleware20260924

/-!
# A finite positive real realization of the affine live correction

The scalar middleware defines the exact quotient between the aligned physical
posterior numerator and the explicit translated raw weight.  This file proves
that the quotient is not an extended-valued artefact: it is everywhere the
`ENNReal.ofReal` image of one continuous, strictly positive real function.

Consequently, constancy of the correction on the literal aligned cell is
equivalent to constancy of this explicit real quotient there.  This reduces
the remaining live-selected identification issue to an ordinary real
quadratic/exponential calculation.  No constancy or identification is asserted.
-/

namespace VPSP.N1AffineLiveCorrectionRealization20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineCoupledNormalEnvelope20260923
open VPSP.G2_2AffineCertifiedNormalTubeChargeClosure20260924
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineAlignedPhysicalInverseCOV20260924
open VPSP.N1AffineExplicitFibrewisePhysicalReassembly20260924
open VPSP.N1AffineExplicitFibrewiseLocalMass20260924
open VPSP.N1AffineLiveScalarNormalizerMiddleware20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- The real aligned physical numerator before applying `ENNReal.ofReal`. -/
def affineAlignedPhysicalRealWeight
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (_P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (z : Plane) : ℝ :=
  (prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight z) *
    residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z

/-- The real coupled Gaussian paired with the fixed-centre explicit chart. -/
def affineExplicitFibrewisePhysicalRealWeight
    (q : affineSheetPlaneStratum ()) (z : Plane) : ℝ :=
  Real.exp (-(((affineExplicitProductChart q z).1 +
    (affineExplicitProductChart q z).2) ^ 2 +
      (affineExplicitProductChart q z).2 ^ 2))

/-- The correction as an ordinary real quotient of two strictly positive
weights.  Unlike the original `ENNReal` quotient, this is directly amenable
to differentiation and quadratic-form calculations. -/
def affineAlignedPhysicalRealCorrection
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (z : Plane) : ℝ :=
  affineAlignedPhysicalRealWeight P prior epsilon z /
    affineExplicitFibrewisePhysicalRealWeight
      (affineAnchoredStratumCenter P.R.A 0) z

/-- The exact logarithmic mismatch between the aligned prior-likelihood
quadratic and the fixed-centre explicit coupled quadratic. -/
def affineAlignedPhysicalLogMismatch
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    (epsilon : ℝ) (z : Plane) : ℝ :=
  (-(‖z‖ ^ 2) / 2 +
      (-(‖affineSheetNSRSSkeleton.residual z‖ ^ 2) / (2 * epsilon ^ 2))) -
    (-(((affineExplicitProductChart
      (affineAnchoredStratumCenter P.R.A 0) z).1 +
        (affineExplicitProductChart
          (affineAnchoredStratumCenter P.R.A 0) z).2) ^ 2 +
      (affineExplicitProductChart
        (affineAnchoredStratumCenter P.R.A 0) z).2 ^ 2))

theorem affineAlignedPhysicalWeight_eq_ofReal_realWeight
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (z : Plane) :
    affineAlignedPhysicalWeight P prior epsilon z =
      ENNReal.ofReal (affineAlignedPhysicalRealWeight P prior epsilon z) := by
  rfl

theorem affineExplicitFibrewisePhysicalWeight_eq_ofReal_realWeight
    (q : affineSheetPlaneStratum ()) (z : Plane) :
    affineExplicitFibrewisePhysicalWeight q z =
      ENNReal.ofReal (affineExplicitFibrewisePhysicalRealWeight q z) := by
  rfl

theorem affineAlignedPhysicalRealWeight_pos
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (z : Plane) :
    0 < affineAlignedPhysicalRealWeight P prior epsilon z := by
  unfold affineAlignedPhysicalRealWeight
  apply mul_pos
  · apply mul_pos prior.normalizingConstant_pos
    unfold NSRSFibreSkeleton.gaussianWeight
    exact Real.exp_pos _
  · unfold residualGaussianLikelihood
    exact Real.exp_pos _

theorem affineExplicitFibrewisePhysicalRealWeight_pos
    (q : affineSheetPlaneStratum ()) (z : Plane) :
    0 < affineExplicitFibrewisePhysicalRealWeight q z := by
  unfold affineExplicitFibrewisePhysicalRealWeight
  exact Real.exp_pos _

theorem affineAlignedPhysicalRealCorrection_pos
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (z : Plane) :
    0 < affineAlignedPhysicalRealCorrection P prior epsilon z := by
  exact div_pos (affineAlignedPhysicalRealWeight_pos P prior epsilon z)
    (affineExplicitFibrewisePhysicalRealWeight_pos
      (affineAnchoredStratumCenter P.R.A 0) z)

/-- Exact exponential form of the real correction.  Thus the only possible
cellwise constant discrepancy is the fixed positive prior scalar times the
exponential of the displayed quadratic mismatch. -/
theorem affineAlignedPhysicalRealCorrection_eq_constant_mul_exp_mismatch
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (z : Plane) :
    affineAlignedPhysicalRealCorrection P prior epsilon z =
      prior.normalizingConstant *
        Real.exp (affineAlignedPhysicalLogMismatch P epsilon z) := by
  unfold affineAlignedPhysicalRealCorrection affineAlignedPhysicalRealWeight
    affineExplicitFibrewisePhysicalRealWeight affineAlignedPhysicalLogMismatch
    NSRSFibreSkeleton.gaussianWeight residualGaussianLikelihood
  rw [Real.exp_sub, Real.exp_add]
  ring

/-- Constancy of the real correction is equivalent pointwise to constancy of
the explicit logarithmic mismatch.  The positive prior normalizer and the
injective exponential introduce no exceptional cases. -/
theorem affineAlignedPhysicalRealCorrection_eq_iff_logMismatch_eq
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (z y : Plane) :
    affineAlignedPhysicalRealCorrection P prior epsilon z =
        affineAlignedPhysicalRealCorrection P prior epsilon y ↔
      affineAlignedPhysicalLogMismatch P epsilon z =
        affineAlignedPhysicalLogMismatch P epsilon y := by
  rw [affineAlignedPhysicalRealCorrection_eq_constant_mul_exp_mismatch,
    affineAlignedPhysicalRealCorrection_eq_constant_mul_exp_mismatch]
  constructor
  · intro h
    have hexp := mul_left_cancel₀ prior.normalizingConstant_pos.ne' h
    exact Real.exp_injective hexp
  · intro h
    rw [h]

/-- Exact removal of extended-real division: the middleware correction is
the `ofReal` image of the displayed positive real quotient. -/
theorem affineAlignedPhysicalCorrection_eq_ofReal_realCorrection
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (z : Plane) :
    affineAlignedPhysicalCorrection P prior epsilon z =
      ENNReal.ofReal (affineAlignedPhysicalRealCorrection P prior epsilon z) := by
  unfold affineAlignedPhysicalCorrection affineAlignedPhysicalRealCorrection
  rw [affineAlignedPhysicalWeight_eq_ofReal_realWeight,
    affineExplicitFibrewisePhysicalWeight_eq_ofReal_realWeight,
    ENNReal.ofReal_div_of_pos
      (affineExplicitFibrewisePhysicalRealWeight_pos
        (affineAnchoredStratumCenter P.R.A 0) z)]

/-- The exact live correction is strictly positive at every ambient point. -/
theorem affineAlignedPhysicalCorrection_pos
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (z : Plane) :
    0 < affineAlignedPhysicalCorrection P prior epsilon z := by
  rw [affineAlignedPhysicalCorrection_eq_ofReal_realCorrection]
  exact ENNReal.ofReal_pos.mpr
    (affineAlignedPhysicalRealCorrection_pos P prior epsilon z)

/-- The exact live correction is finite at every ambient point. -/
theorem affineAlignedPhysicalCorrection_ne_top
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (z : Plane) :
    affineAlignedPhysicalCorrection P prior epsilon z ≠ ∞ := by
  rw [affineAlignedPhysicalCorrection_eq_ofReal_realCorrection]
  exact ENNReal.ofReal_ne_top

theorem continuous_affineAlignedPhysicalRealWeight
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) :
    Continuous (affineAlignedPhysicalRealWeight P prior epsilon) := by
  exact (prior.continuous_gaussianDensity.mul
    (continuous_residualGaussianLikelihood affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility epsilon))

theorem continuous_affineExplicitFibrewisePhysicalRealWeight
    (q : affineSheetPlaneStratum ()) :
    Continuous (affineExplicitFibrewisePhysicalRealWeight q) := by
  have hchart := continuous_affineExplicitProductChart q
  exact Real.continuous_exp.comp
    (((((continuous_fst.comp hchart).add (continuous_snd.comp hchart)).pow 2).add
      ((continuous_snd.comp hchart).pow 2)).neg)

theorem continuous_affineAlignedPhysicalRealCorrection
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) :
    Continuous (affineAlignedPhysicalRealCorrection P prior epsilon) := by
  apply (continuous_affineAlignedPhysicalRealWeight P prior epsilon).div
    (continuous_affineExplicitFibrewisePhysicalRealWeight
      (affineAnchoredStratumCenter P.R.A 0))
  intro z
  exact (affineExplicitFibrewisePhysicalRealWeight_pos
    (affineAnchoredStratumCenter P.R.A 0) z).ne'

/-- The `ENNReal` correction is measurable because it is the `ofReal` image
of the continuous real correction. -/
theorem measurable_affineAlignedPhysicalCorrection
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) :
    Measurable (affineAlignedPhysicalCorrection P prior epsilon) := by
  rw [show affineAlignedPhysicalCorrection P prior epsilon =
      fun z => ENNReal.ofReal
        (affineAlignedPhysicalRealCorrection P prior epsilon z) by
    funext z
    exact affineAlignedPhysicalCorrection_eq_ofReal_realCorrection
      P prior epsilon z]
  exact (continuous_affineAlignedPhysicalRealCorrection P prior epsilon).measurable.ennreal_ofReal

/-- Equality of correction values is exactly equality of their ordinary real
representatives; no information is lost through `ofReal`, since both are
strictly positive. -/
theorem affineAlignedPhysicalCorrection_eq_iff_realCorrection_eq
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (z y : Plane) :
    affineAlignedPhysicalCorrection P prior epsilon z =
        affineAlignedPhysicalCorrection P prior epsilon y ↔
      affineAlignedPhysicalRealCorrection P prior epsilon z =
        affineAlignedPhysicalRealCorrection P prior epsilon y := by
  rw [affineAlignedPhysicalCorrection_eq_ofReal_realCorrection,
    affineAlignedPhysicalCorrection_eq_ofReal_realCorrection]
  exact ENNReal.ofReal_eq_ofReal_iff
    (affineAlignedPhysicalRealCorrection_pos P prior epsilon z).le
    (affineAlignedPhysicalRealCorrection_pos P prior epsilon y).le

/-- Cellwise constancy has now been reduced without loss to the explicit
continuous real quotient.  Establishing or refuting this predicate is the
remaining quadratic-form problem. -/
theorem correction_pairwise_constant_on_cell_iff_real
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) :
    (∀ z ∈ P.cell, ∀ y ∈ P.cell,
      affineAlignedPhysicalCorrection P prior epsilon z =
        affineAlignedPhysicalCorrection P prior epsilon y) ↔
    (∀ z ∈ P.cell, ∀ y ∈ P.cell,
      affineAlignedPhysicalRealCorrection P prior epsilon z =
        affineAlignedPhysicalRealCorrection P prior epsilon y) := by
  constructor <;> intro h z hz y hy
  · exact (affineAlignedPhysicalCorrection_eq_iff_realCorrection_eq
      P prior epsilon z y).mp (h z hz y hy)
  · exact (affineAlignedPhysicalCorrection_eq_iff_realCorrection_eq
      P prior epsilon z y).mpr (h z hz y hy)

/-- Final lossless reduction: constancy of the original `ENNReal` correction
on the exact cell is equivalent to constancy of one displayed real
log-mismatch there. -/
theorem correction_pairwise_constant_on_cell_iff_logMismatch
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) :
    (∀ z ∈ P.cell, ∀ y ∈ P.cell,
      affineAlignedPhysicalCorrection P prior epsilon z =
        affineAlignedPhysicalCorrection P prior epsilon y) ↔
    (∀ z ∈ P.cell, ∀ y ∈ P.cell,
      affineAlignedPhysicalLogMismatch P epsilon z =
        affineAlignedPhysicalLogMismatch P epsilon y) := by
  rw [correction_pairwise_constant_on_cell_iff_real]
  constructor <;> intro h z hz y hy
  · exact (affineAlignedPhysicalRealCorrection_eq_iff_logMismatch_eq
      P prior epsilon z y).mp (h z hz y hy)
  · exact (affineAlignedPhysicalRealCorrection_eq_iff_logMismatch_eq
      P prior epsilon z y).mpr (h z hz y hy)

end
end VPSP.N1AffineLiveCorrectionRealization20260924

#print axioms VPSP.N1AffineLiveCorrectionRealization20260924.affineAlignedPhysicalCorrection_eq_ofReal_realCorrection
#print axioms VPSP.N1AffineLiveCorrectionRealization20260924.affineAlignedPhysicalCorrection_pos
#print axioms VPSP.N1AffineLiveCorrectionRealization20260924.affineAlignedPhysicalCorrection_ne_top
#print axioms VPSP.N1AffineLiveCorrectionRealization20260924.measurable_affineAlignedPhysicalCorrection
#print axioms VPSP.N1AffineLiveCorrectionRealization20260924.correction_pairwise_constant_on_cell_iff_real
#print axioms VPSP.N1AffineLiveCorrectionRealization20260924.affineAlignedPhysicalRealCorrection_eq_constant_mul_exp_mismatch
#print axioms VPSP.N1AffineLiveCorrectionRealization20260924.correction_pairwise_constant_on_cell_iff_logMismatch
