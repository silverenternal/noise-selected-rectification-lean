import Research.NoiseSelectedRectification.N2AffineZeroCoverCanonicalAllocation20260927
import Research.NoiseSelectedRectification.N2AffineBallDisjointificationTrace20260927
import Research.NoiseSelectedRectification.N2AffineCertifiedPhysicalCoefficient20260927
import Research.NoiseSelectedRectification.N2AffineCertifiedCellActualLimit20260927

/-! Ball provenance, exact zero-section Gaussian coefficients, and their
conservation for the independent original zero-cover allocation. -/

namespace VPSP.N2AffineZeroCoverCoefficient20260927

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSGlobalPhysicalCover
open VPSP.P2NSRSCountableOwnershipCover VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSLocalCOVCell
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.N1AffineHorizontalGaussianTransport20260924
open VPSP.N2AffineZeroCoverCanonicalAllocation20260927
open VPSP.N2AffineBallDisjointificationTrace20260927
open VPSP.N2AffineCertifiedPhysicalCoefficient20260927
open VPSP.N2AffineCertifiedCellActualLimit20260927
open VPSP.N2AffineCertifiedCellTraceDCT20260927
open VPSP.G2_2AffineSheetGaussianPrior20260923
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NormalOnlyAffineRescaling

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

abbrev Plane := NSRSAmbient 2

private def zeroCoverCenters (n : ℕ) : affineSheetNSRSSkeleton.zeroFibre :=
  globalCanonicalAllocationCenters affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership affineZeroFibre_nonempty n

def zeroCoverBallCenter (n : ℕ) : Plane := zeroCoverCenters n

def zeroCoverBallRadius (n : ℕ) : ℝ :=
  1 / ((reciprocalGridCanonicalOwnedCOVCellIndex affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership
    (chosenStratumOfZeroFibre affineSheetNSRSSkeleton (zeroCoverCenters n))
    ⟨zeroCoverCenters n,
      mem_chosenStratumOfZeroFibre affineSheetNSRSSkeleton (zeroCoverCenters n)⟩ : ℝ) + 1)

/-- Literal original ambient parent is the Euclidean ball attached to the
selected zero-fibre centre and its existing reciprocal-grid radius. -/
theorem zeroCover_globalSource_eq_ballParent (n : ℕ) :
    globalCanonicalAllocationSource affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership affineZeroFibre_nonempty n =
      ballParent zeroCoverBallCenter zeroCoverBallRadius n := by
  rfl

theorem zeroCover_globalCell_eq_disjointifiedBall (n : ℕ) :
    globalCanonicalAllocatedCell affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership affineZeroFibre_nonempty n =
      disjointifyCover (ballParent zeroCoverBallCenter zeroCoverBallRadius) n := by
  rfl

/-- Its physical normal-ray indicator has the a.e. zero-section trace needed
for Gaussian DCT; there is no new trace premise. -/
theorem affineZeroCoverCell_hasAENormalIndicatorTrace (n : ℕ) :
    VPSP.N2AffineCertifiedCellTraceDCT20260927.HasAENormalIndicatorTrace
      (affineZeroCoverCell n) := by
  change VPSP.N2AffineCertifiedCellTraceDCT20260927.HasAENormalIndicatorTrace
    (affineSheetGlobalProductCoordinateInv ⁻¹'
      globalCanonicalAllocatedCell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership affineZeroFibre_nonempty n)
  rw [zeroCover_globalCell_eq_disjointifiedBall]
  exact hasAENormalIndicatorTrace_disjointifiedBall
    zeroCoverBallCenter zeroCoverBallRadius n

/-- The exact zero-normal section of the same original selected cell. -/
def zeroCoverTangentSection (n : ℕ) : Set ℝ :=
  {t : ℝ | ((0 : ℝ), t) ∈ affineZeroCoverCell n}

/-- The true normalized Gaussian coefficient for one zero-cover cell. -/
def zeroCoverCoefficient (n : ℕ) : ℝ :=
  (gaussianReal 0 1).real (zeroCoverTangentSection n)

theorem measurableSet_zeroCoverTangentSection (n : ℕ) :
    MeasurableSet (zeroCoverTangentSection n) :=
  (measurableSet_affineZeroCoverCell n).preimage (by fun_prop)

theorem zeroCoverTangentSection_pairwiseDisjoint :
    Pairwise (Function.onFun Disjoint zeroCoverTangentSection) := by
  intro n m hnm
  exact (pairwiseDisjoint_affineZeroCoverCell hnm).preimage
    (fun t : ℝ => ((0 : ℝ), t))

theorem zeroCoverTangentSection_iUnion_eq_univ :
    (⋃ n, zeroCoverTangentSection n) = Set.univ := by
  ext t
  constructor
  · intro _
    trivial
  · intro _
    have hraw := affineZeroCover_zeroLine_covered
      (show ((0 : ℝ), t) ∈ ({(0 : ℝ)} : Set ℝ) ×ˢ Set.univ from ⟨rfl, trivial⟩)
    have hselected : ((0 : ℝ), t) ∈ ⋃ n, affineZeroCoverCell n := by
      have hfun : affineZeroCoverCell = disjointifyCover affineZeroCoverSource := by
        funext n
        exact affineZeroCoverCell_eq_disjointify n
      rw [hfun, iUnion_disjointifyCover_eq]
      exact hraw
    rcases Set.mem_iUnion.mp hselected with ⟨n, hn⟩
    exact Set.mem_iUnion.mpr ⟨n, hn⟩

/-- The cell coefficients conserve the entire tangent Gaussian mass. -/
theorem hasSum_zeroCoverCoefficient_one : HasSum zeroCoverCoefficient 1 := by
  have hsum : (∑' n, (gaussianReal 0 1) (zeroCoverTangentSection n)) = 1 := by
    rw [← measure_iUnion zeroCoverTangentSection_pairwiseDisjoint
      measurableSet_zeroCoverTangentSection,
      zeroCoverTangentSection_iUnion_eq_univ]
    simp
  have hfinite : (∑' n, (gaussianReal 0 1) (zeroCoverTangentSection n)) ≠ ∞ := by
    rw [hsum]
    exact ENNReal.one_ne_top
  have hsingle : ∀ n, (gaussianReal 0 1) (zeroCoverTangentSection n) ≠ ∞ := by
    intro n
    exact ne_top_of_le_ne_top hfinite (ENNReal.le_tsum n)
  have hsummable : Summable zeroCoverCoefficient :=
    ENNReal.summable_toReal hfinite
  have hsumReal : (∑' n, zeroCoverCoefficient n) = 1 := by
    change (∑' n, ((gaussianReal 0 1) (zeroCoverTangentSection n)).toReal) = 1
    rw [← ENNReal.tsum_toReal_eq hsingle, hsum]
    rfl
  rw [← hsumReal]
  exact hsummable.hasSum

/-- Actual affine Gaussian likelihood on one original zero-cover ambient cell
has the coefficient of its own exact zero-normal section. -/
theorem tendsto_zeroCover_actualCell_likelihood_div_epsilon (n : ℕ) :
    Tendsto (fun epsilon : ℝ =>
      (∫ z in globalCanonicalAllocatedCell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership affineZeroFibre_nonempty n,
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
          ∂affineSheetStandardGaussianPrior) / epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 (zeroCoverCoefficient n)) := by
  let S := globalCanonicalAllocatedCell affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership affineZeroFibre_nonempty n
  let C := affineZeroCoverCell n
  have hS : MeasurableSet S := measurableSet_globalCanonicalAllocatedCell
    affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership affineZeroFibre_nonempty n
  have hC : MeasurableSet C := measurableSet_affineZeroCoverCell n
  have hDCT := tendsto_affine_movingCell_integral_of_ae_trace C hC
    (affineZeroCoverCell_hasAENormalIndicatorTrace n)
  have heq : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ z in S, residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
        ∂affineSheetStandardGaussianPrior) / epsilon =
      ∫ p : ℝ × ℝ,
        (if normalAffine 0 epsilon p ∈ C then (1 : ℝ) else 0) *
          ((gaussianPDFReal 0 1 (epsilon * p.1) *
            Real.exp (-(p.1 ^ 2) / 2)) * gaussianPDFReal 0 1 p.2)
        ∂((volume : Measure ℝ).prod volume) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact affine_actualCell_div_epsilon_eq_movingIntegral S hS hepsilon
  have hnonneg : 0 ≤ ∫ t in zeroCoverTangentSection n,
      gaussianPDFReal 0 1 t :=
    integral_nonneg fun t => gaussianPDFReal_nonneg 0 1 t
  have hcharge : (∫ t in {t : ℝ | (0, t) ∈ C}, gaussianPDFReal 0 1 t) =
      zeroCoverCoefficient n := by
    change (∫ t in zeroCoverTangentSection n, gaussianPDFReal 0 1 t) =
      ((gaussianReal 0 1) (zeroCoverTangentSection n)).toReal
    rw [gaussianReal_apply_eq_integral 0 (by norm_num)]
    exact (ENNReal.toReal_ofReal hnonneg).symm
  rw [affine_zeroTrace_integral_eq_gaussian_tangent_integral C hC,
    hcharge] at hDCT
  exact hDCT.congr' (heq.mono fun epsilon h => h.symm)

end
end VPSP.N2AffineZeroCoverCoefficient20260927

#print axioms VPSP.N2AffineZeroCoverCoefficient20260927.affineZeroCoverCell_hasAENormalIndicatorTrace
#print axioms VPSP.N2AffineZeroCoverCoefficient20260927.hasSum_zeroCoverCoefficient_one

#print axioms VPSP.N2AffineZeroCoverCoefficient20260927.tendsto_zeroCover_actualCell_likelihood_div_epsilon
