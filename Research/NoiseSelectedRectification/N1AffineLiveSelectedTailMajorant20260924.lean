import Research.NoiseSelectedRectification.N1AffineLiveSelectedMassSandwich20260924
import Research.NoiseSelectedRectification.G1_2AffineLiteralDownstreamBudget20260924
import Research.NoiseSelectedRectification.P2NSRSGaussianCellDomination

/-!
# Summable live-tail majorant for the affine selected cells

The compact correction sandwich supplies a finite upper constant separately
for every literal aligned cell.  This file packages that witness without
changing the cell, prior, noise, raw density, or live selected measure.

The strongest conclusion uses a direct Gaussian majorant.  On any fixed
pairwise-disjoint measurable aligned-cell family, exact live total-COV and
`residualGaussianLikelihood <= 1` bound every live cell mass by the compatible
Gaussian-prior mass on that same cell.  Global Gaussian integrability then
gives a finite `tsum` and uniform finite-head tails for `0 < epsilon < 1`.

The older correction-times-intrinsic route is retained as conditional
middleware with its two comparison hypotheses visible.  The direct route
does not need either hypothesis.  Both routes still require a fixed
pair-indexed disjoint aligned-cell family with exact live COV on every cell.
-/

namespace VPSP.N1AffineLiveSelectedTailMajorant20260924

open Set MeasureTheory
open scoped ENNReal NNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.P2NSRSGaussianCellDomination
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineAlignedPhysicalInverseCOV20260924
open VPSP.G2_2AffineCertifiedNormalTubeChargeClosure20260924
open VPSP.N1AffineExplicitFibrewiseLocalMass20260924
open VPSP.N1AffineLiveMeasureCOVSubsetInterface20260924
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924
open VPSP.N1AffineLiveSelectedMassSandwich20260924
open VPSP.G1_2AffineLiteralDownstreamBudget20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- The exact translated-raw mass occurring in the live mass sandwich. -/
def affineAlignedTranslatedRawCellMass
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) : ℝ≥0∞ :=
  ∫⁻ z in P.cell,
    affineExplicitFibrewisePhysicalWeight
      (affineAnchoredStratumCenter P.R.A 0) z ∂volume

/-- The exact live selected total mass occurring in the live mass sandwich. -/
def affineLiveSelectedTotalMass
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) : ℝ≥0∞ :=
  affineLiveSelectedCellMeasure P prior epsilon Set.univ

/-- A typed record of the upper half of the literal one-cell sandwich. -/
structure LiveSelectedCellUpperMajorant
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) where
  constant : ℝ≥0
  constant_pos : 0 < constant
  live_le : affineLiveSelectedTotalMass P prior epsilon ≤
    (constant : ℝ≥0∞) * affineAlignedTranslatedRawCellMass P

/-- The compact sandwich canonically supplies a finite positive upper
majorant for the unchanged literal live cell. -/
theorem exists_liveSelectedCellUpperMajorant
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ)
    (hsubset : HasAffineAlignedMeasurableSubsetCOV P prior epsilon) :
    Nonempty (LiveSelectedCellUpperMajorant P prior epsilon) := by
  obtain ⟨m, M, hm, hM, hlower, hupper⟩ :=
    exists_liveSelected_totalMass_sandwich P prior epsilon hsubset
  refine ⟨⟨M, hM, ?_⟩⟩
  simpa only [affineLiveSelectedTotalMass,
    affineAlignedTranslatedRawCellMass] using hupper

/-- A fixed choice of the upper witness.  This adds no analytic assumption;
it only makes the existential sandwich usable by countable middleware. -/
noncomputable def liveSelectedCellUpperMajorant
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ)
    (hsubset : HasAffineAlignedMeasurableSubsetCOV P prior epsilon) :
    LiveSelectedCellUpperMajorant P prior epsilon :=
  Classical.choice (exists_liveSelectedCellUpperMajorant P prior epsilon hsubset)

theorem affineLiveSelectedTotalMass_le_chosenUpper_mul_raw
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ)
    (hsubset : HasAffineAlignedMeasurableSubsetCOV P prior epsilon) :
    affineLiveSelectedTotalMass P prior epsilon ≤
      ((liveSelectedCellUpperMajorant P prior epsilon hsubset).constant : ℝ≥0∞) *
        affineAlignedTranslatedRawCellMass P :=
  (liveSelectedCellUpperMajorant P prior epsilon hsubset).live_le

/-- The epsilon-independent Gaussian-prior mass of a measurable ambient
cell.  This is a stronger live majorant than the correction-times-raw route:
the residual likelihood is at most one pointwise. -/
def affineGaussianPriorCellBudget
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (cell : Set Plane) : ℝ≥0∞ :=
  ∫⁻ z in cell, ENNReal.ofReal
    (prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight z) ∂volume

/-- The full compatible Gaussian density has finite mass even when the caller
has not separately installed a probability-measure instance. -/
theorem lintegral_affineGaussianPriorDensity_lt_top
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure) :
    (∫⁻ z : Plane, ENNReal.ofReal
      (prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight z)
        ∂volume) < ∞ := by
  let f : Plane → ℝ := fun z =>
    prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight z
  have hf_nonneg : 0 ≤ᵐ[volume] f := Filter.Eventually.of_forall fun z => by
    dsimp only [f]
    exact prior.density_nonneg z
  have hf_integrable : Integrable f volume := by
    dsimp only [f]
    exact (integrable_gaussianWeight affineSheetNSRSSkeleton).const_mul
      prior.normalizingConstant
  exact (hasFiniteIntegral_iff_ofReal hf_nonneg).mp
    hf_integrable.hasFiniteIntegral

/-- Pairwise-disjoint measurable cells receive a summable Gaussian-prior
budget.  No `G_q`, correction maximum, or identification with the translated
raw pair owners is needed. -/
theorem tsum_affineGaussianPriorCellBudget_ne_top
    {I : Type*} [Countable I]
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (cell : I → Set Plane)
    (hcell_measurable : ∀ i, MeasurableSet (cell i))
    (hcell_disjoint : Pairwise (Function.onFun Disjoint cell)) :
    (∑' i, affineGaussianPriorCellBudget prior (cell i)) ≠ ∞ := by
  apply ne_of_lt
  rw [show (∑' i, affineGaussianPriorCellBudget prior (cell i)) =
      ∫⁻ z in ⋃ i, cell i,
        ENNReal.ofReal
          (prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight z)
          ∂volume by
    symm
    exact MeasureTheory.lintegral_iUnion hcell_measurable hcell_disjoint
      (fun z => ENNReal.ofReal
        (prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight z))]
  exact lt_of_le_of_lt
    (lintegral_mono'
      (Measure.restrict_mono (Set.subset_univ _) le_rfl) le_rfl)
    (by
      simpa only [Measure.restrict_univ] using
        (lintegral_affineGaussianPriorDensity_lt_top prior))

/-- Exact live mass on one aligned cell is bounded directly by its ambient
Gaussian-prior mass.  The proof uses the total live COV equality and
`residualGaussianLikelihood ≤ 1`; it never mentions the raw correction. -/
theorem affineLiveSelectedTotalMass_le_gaussianPriorCellBudget
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hsubset : HasAffineAlignedMeasurableSubsetCOV P prior epsilon) :
    affineLiveSelectedTotalMass P prior epsilon ≤
      affineGaussianPriorCellBudget prior P.cell := by
  rw [affineLiveSelectedTotalMass,
    affineLiveSelectedCellMeasure_univ_eq_alignedPhysical
      P prior epsilon hsubset]
  simpa only [affineAlignedPhysicalWeight, affineGaussianPriorCellBudget,
    mul_assoc] using
    (lintegral_gaussianWeighted_residual_le_weight
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility hepsilon
      prior.normalizingConstant prior.normalizingConstant_pos.le P.cell
      P.cell_measurable)

/-- The direct Gaussian majorant is a uniform downstream budget for any
fixed pairwise-disjoint family of literal aligned cells. -/
def affineLiveSelectedGaussianMajorantSpec
    {I : Type*} [Countable I]
    (qAligned : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (P : I → AffineAlignedFirstNormalTubeCell qAligned hnonescape)
    (hcell_disjoint : Pairwise (Function.onFun Disjoint (fun i => (P i).cell)))
    (hsubset : ∀ epsilon, 0 < epsilon → epsilon < 1 → ∀ i,
      HasAffineAlignedMeasurableSubsetCOV (P i) prior epsilon) :
    P2UniformCellIntegralBudget.Spec I where
  epsilonMax := 1
  epsilonMax_pos := by norm_num
  budget := fun i => affineGaussianPriorCellBudget prior (P i).cell
  budget_finite := tsum_affineGaussianPriorCellBudget_ne_top prior
    (fun i => (P i).cell) (fun i => (P i).cell_measurable) hcell_disjoint
  mass := fun epsilon i => affineLiveSelectedTotalMass (P i) prior epsilon
  mass_le_budget := by
    intro epsilon hepsilon hsmall i
    exact affineLiveSelectedTotalMass_le_gaussianPriorCellBudget
      (P i) prior hepsilon (hsubset epsilon hepsilon hsmall i)

/-- At each positive noise level the live cell-mass series is finite.  This
is the explicit `tsum_ne_top` form of the Gaussian majorant. -/
theorem tsum_affineLiveSelectedTotalMass_ne_top
    {I : Type*} [Countable I]
    (qAligned : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (P : I → AffineAlignedFirstNormalTubeCell qAligned hnonescape)
    (hcell_disjoint : Pairwise (Function.onFun Disjoint (fun i => (P i).cell)))
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hsubset : ∀ i,
      HasAffineAlignedMeasurableSubsetCOV (P i) prior epsilon) :
    (∑' i, affineLiveSelectedTotalMass (P i) prior epsilon) ≠ ∞ := by
  apply ne_top_of_le_ne_top
    (tsum_affineGaussianPriorCellBudget_ne_top prior
      (fun i => (P i).cell) (fun i => (P i).cell_measurable) hcell_disjoint)
  apply ENNReal.tsum_le_tsum
  intro i
  exact affineLiveSelectedTotalMass_le_gaussianPriorCellBudget
    (P i) prior hepsilon (hsubset i)

/-- One finite head controls the live selected tail uniformly for all
`0 < epsilon < 1`.  This is the strongest current live-tail theorem: its
majorant is the ambient Gaussian prior restricted to the same disjoint cells. -/
theorem exists_finset_affineLiveSelectedTotalMass_gaussian_tail_lt
    {I : Type*} [Countable I]
    (qAligned : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (P : I → AffineAlignedFirstNormalTubeCell qAligned hnonescape)
    (hcell_disjoint : Pairwise (Function.onFun Disjoint (fun i => (P i).cell)))
    (hsubset : ∀ epsilon, 0 < epsilon → epsilon < 1 → ∀ i,
      HasAffineAlignedMeasurableSubsetCOV (P i) prior epsilon)
    {delta : ℝ≥0∞} (hdelta : 0 < delta) :
    ∃ head : Finset I, ∀ epsilon, 0 < epsilon → epsilon < 1 →
      (∑' i : {i // i ∉ head},
        affineLiveSelectedTotalMass (P i) prior epsilon) < delta := by
  simpa [affineLiveSelectedGaussianMajorantSpec] using
    (P2UniformCellIntegralBudget.exists_finset_uniform_tail_lt
      (affineLiveSelectedGaussianMajorantSpec qAligned hnonescape prior P
        hcell_disjoint hsubset) hdelta)

/-- The exact conditional intrinsic majorant spec.  `hcorrection` is the
uniform correction bound, while `hraw` is the literal same-pair bridge absent
from the current aligned-cell producer.  Once these are supplied, the budget
is the already proved affine translated-raw `G_q` budget times one finite
constant. -/
def affineLiveSelectedIntrinsicMajorantSpec
    (qIntrinsic qAligned : ℕ)
    (qPhysical : affineSheetPlaneStratum ()) (R : ℝ) (hR : 0 ≤ R)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (P : ℝ → (ℕ × ℕ) → AffineAlignedFirstNormalTubeCell qAligned hnonescape)
    (hsubset : ∀ epsilon p,
      HasAffineAlignedMeasurableSubsetCOV (P epsilon p) prior epsilon)
    (C : ℝ≥0)
    (hcorrection : ∀ epsilon, 0 < epsilon → epsilon < 1 → ∀ p,
      (liveSelectedCellUpperMajorant
        (P epsilon p) prior epsilon (hsubset epsilon p)).constant ≤ C)
    (hraw : ∀ epsilon, 0 < epsilon → epsilon < 1 → ∀ p,
      affineAlignedTranslatedRawCellMass (P epsilon p) ≤
        affineTranslatedRawPairMass
          qPhysical R A hnonescape hne epsilon p) :
    P2UniformCellIntegralBudget.Spec (ℕ × ℕ) where
  epsilonMax := 1
  epsilonMax_pos := by norm_num
  budget := fun p => (C : ℝ≥0∞) *
    affineTranslatedRawPairBudget R A hnonescape hne p
  budget_finite := by
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (by simp)
      (tsum_affineTranslatedRawPairBudget_ne_top
        qIntrinsic R A hnonescape hne)
  mass := fun epsilon p =>
    affineLiveSelectedTotalMass (P epsilon p) prior epsilon
  mass_le_budget := by
    intro epsilon hepsilon hsmall p
    calc
      affineLiveSelectedTotalMass (P epsilon p) prior epsilon ≤
          ((liveSelectedCellUpperMajorant
            (P epsilon p) prior epsilon (hsubset epsilon p)).constant : ℝ≥0∞) *
            affineAlignedTranslatedRawCellMass (P epsilon p) :=
        affineLiveSelectedTotalMass_le_chosenUpper_mul_raw
          (P epsilon p) prior epsilon (hsubset epsilon p)
      _ ≤ (C : ℝ≥0∞) *
          affineAlignedTranslatedRawCellMass (P epsilon p) := by
        exact mul_le_mul_right'
          (by exact_mod_cast hcorrection epsilon hepsilon hsmall p) _
      _ ≤ (C : ℝ≥0∞) *
          affineTranslatedRawPairMass
            qPhysical R A hnonescape hne epsilon p := by
        exact mul_le_mul_left' (hraw epsilon hepsilon hsmall p) _
      _ ≤ (C : ℝ≥0∞) *
          affineTranslatedRawPairBudget R A hnonescape hne p := by
        exact mul_le_mul_left'
          (affineTranslatedRawPairMass_le_budget
            qPhysical R hR A hnonescape hne epsilon p) _

/-- Uniform finite-head live-tail decay, derived from the literal intrinsic
`G_q` budget once the two exact missing comparisons are supplied. -/
theorem exists_finset_affineLiveSelectedTotalMass_tail_lt
    (qIntrinsic qAligned : ℕ)
    (qPhysical : affineSheetPlaneStratum ()) (R : ℝ) (hR : 0 ≤ R)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (P : ℝ → (ℕ × ℕ) → AffineAlignedFirstNormalTubeCell qAligned hnonescape)
    (hsubset : ∀ epsilon p,
      HasAffineAlignedMeasurableSubsetCOV (P epsilon p) prior epsilon)
    (C : ℝ≥0)
    (hcorrection : ∀ epsilon, 0 < epsilon → epsilon < 1 → ∀ p,
      (liveSelectedCellUpperMajorant
        (P epsilon p) prior epsilon (hsubset epsilon p)).constant ≤ C)
    (hraw : ∀ epsilon, 0 < epsilon → epsilon < 1 → ∀ p,
      affineAlignedTranslatedRawCellMass (P epsilon p) ≤
        affineTranslatedRawPairMass
          qPhysical R A hnonescape hne epsilon p)
    {delta : ℝ≥0∞} (hdelta : 0 < delta) :
    ∃ head : Finset (ℕ × ℕ), ∀ epsilon, 0 < epsilon → epsilon < 1 →
      (∑' p : {p // p ∉ head},
        affineLiveSelectedTotalMass (P epsilon p) prior epsilon) < delta := by
  simpa [affineLiveSelectedIntrinsicMajorantSpec] using
    (P2UniformCellIntegralBudget.exists_finset_uniform_tail_lt
      (affineLiveSelectedIntrinsicMajorantSpec
        qIntrinsic qAligned qPhysical R hR A hnonescape hne prior P hsubset C
        hcorrection hraw) hdelta)

end
end VPSP.N1AffineLiveSelectedTailMajorant20260924

#print axioms VPSP.N1AffineLiveSelectedTailMajorant20260924.exists_liveSelectedCellUpperMajorant
#print axioms VPSP.N1AffineLiveSelectedTailMajorant20260924.affineLiveSelectedTotalMass_le_chosenUpper_mul_raw
#print axioms VPSP.N1AffineLiveSelectedTailMajorant20260924.tsum_affineGaussianPriorCellBudget_ne_top
#print axioms VPSP.N1AffineLiveSelectedTailMajorant20260924.affineLiveSelectedTotalMass_le_gaussianPriorCellBudget
#print axioms VPSP.N1AffineLiveSelectedTailMajorant20260924.affineLiveSelectedGaussianMajorantSpec
#print axioms VPSP.N1AffineLiveSelectedTailMajorant20260924.tsum_affineLiveSelectedTotalMass_ne_top
#print axioms VPSP.N1AffineLiveSelectedTailMajorant20260924.exists_finset_affineLiveSelectedTotalMass_gaussian_tail_lt
#print axioms VPSP.N1AffineLiveSelectedTailMajorant20260924.affineLiveSelectedIntrinsicMajorantSpec
#print axioms VPSP.N1AffineLiveSelectedTailMajorant20260924.exists_finset_affineLiveSelectedTotalMass_tail_lt
