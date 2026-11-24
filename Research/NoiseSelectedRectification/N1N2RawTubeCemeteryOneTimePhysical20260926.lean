import Research.NoiseSelectedRectification.N1N2RawTubeCemeteryFiniteNoiseMass20260926
import Research.NoiseSelectedRectification.N1N2RawTubeCemeteryEnergyGate20260926

/-!
The countable raw cemeteries have one physical union.  A least-index
allocation gives every physical point in that union one chart owner, even
when the original chart images overlap.  Its Gaussian mass is bounded by
the single promoted gap tail.  Per-cell raw COV controls the undisjointified
images; it does not identify a sum of those images with this union.
-/

namespace VPSP.N1N2RawTubeCemeteryOneTimePhysical20260926

open MeasureTheory Set
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P1EnergyGapPosteriorTail
open VPSP.N1CertifiedRadiusAnchoredAllocation20260925
open VPSP.N1N2CertifiedNormalTubeIncidence20260926
open VPSP.N1N2RawTubeCemeteryEnergyGate20260926
open VPSP.N1GenericFiniteNoiseIntegratedCharge20260925
open VPSP.P2NSRSCountableOwnershipCover

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]
  (data : NSRSFibreSkeleton d m ι)
  (hclean : HasCleanStratumCompatibility data)
  (howner : HasLocalStratumOwnership data)
  (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
  (hne : data.zeroFibre.Nonempty)
  (A : CertifiedRadiusAnchoredSliceAllocation data hclean)

private def physicalCell (epsilon : ℝ) (i : ℕ) : Set (NSRSAmbient d) :=
  rawNormalPhysicalPoint data hclean A i epsilon ''
    rawTubeCemetery data hclean howner hnonescape hne A i epsilon

/-- The first chart containing a physical point owns it. -/
def firstPhysicalCell (epsilon : ℝ) (i : ℕ) : Set (NSRSAmbient d) :=
  disjointifyCover (physicalCell data hclean howner hnonescape hne A epsilon) i

theorem measurableSet_firstPhysicalCell (epsilon : ℝ)
    (himage : ∀ i, MeasurableSet
      (physicalCell data hclean howner hnonescape hne A epsilon i)) (i : ℕ) :
    MeasurableSet (firstPhysicalCell data hclean howner hnonescape hne A epsilon i) := by
  exact measurableSet_disjointifyCover _ himage i

theorem firstPhysicalCell_subset_cell (epsilon : ℝ) (i : ℕ) :
    firstPhysicalCell data hclean howner hnonescape hne A epsilon i ⊆
      physicalCell data hclean howner hnonescape hne A epsilon i :=
  Set.sdiff_subset

theorem pairwise_disjoint_firstPhysicalCell (epsilon : ℝ) :
    Pairwise (Function.onFun Disjoint
      (firstPhysicalCell data hclean howner hnonescape hne A epsilon)) := by
  exact pairwiseDisjoint_disjointifyCover _

theorem union_firstPhysicalCell (epsilon : ℝ) :
    (⋃ i, firstPhysicalCell data hclean howner hnonescape hne A epsilon i) =
      allRawCemeteryPhysicalPoints data hclean howner hnonescape hne A epsilon := by
  exact iUnion_disjointifyCover_eq _

/-- A local COV/named-budget bound for the full chart image descends to its
one-time physical share.  The `hbudget` premise is exactly the conclusion of
`ofReal_physicalCemeteryNormalized_le_finiteNoiseCellMass`; that theorem's
analytic and IFT premises must be supplied for each chart separately. -/
theorem firstPhysicalCell_normalized_le_finiteNoiseCellMass
    {mu : Measure (NSRSAmbient d)} [IsProbabilityMeasure mu]
    (prior : GaussianPriorCompatibility data mu)
    (stratumDim : ι → ℕ) (alpha : ι) (i : ℕ)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hbudget :
      ENNReal.ofReal
        ((∫ z in physicalCell data hclean howner hnonescape hne A epsilon i,
            residualGaussianLikelihood data epsilon z ∂mu) /
          epsilon ^ Module.finrank ℝ
            (fderiv ℝ data.forward (A.anchored.center i : NSRSAmbient d)).toLinearMap.range) ≤
        finiteNoiseCellMass hclean prior stratumDim alpha
          (A.anchored.center i : NSRSAmbient d) (A.radius i) epsilon
          (A.anchored.tangentCell i)) :
    ENNReal.ofReal
      ((∫ z in firstPhysicalCell data hclean howner hnonescape hne A epsilon i,
          residualGaussianLikelihood data epsilon z ∂mu) /
        epsilon ^ Module.finrank ℝ
          (fderiv ℝ data.forward (A.anchored.center i : NSRSAmbient d)).toLinearMap.range) ≤
      finiteNoiseCellMass hclean prior stratumDim alpha
        (A.anchored.center i : NSRSAmbient d) (A.radius i) epsilon
        (A.anchored.tangentCell i) := by
  have hInt : Integrable (residualGaussianLikelihood data epsilon) mu := by
    rw [residualGaussianLikelihood_eq_energyGapLikelihood]
    exact integrable_energyGapLikelihood mu (measurable_residualEnergy data hclean)
      (residualEnergy_nonneg data) hepsilon
  have hNonneg : 0 ≤ᵐ[mu.restrict
      (physicalCell data hclean howner hnonescape hne A epsilon i)]
      residualGaussianLikelihood data epsilon :=
    Filter.Eventually.of_forall (fun z =>
      (residualGaussianLikelihood_nonneg_le_one data hepsilon z).1)
  have hSub : firstPhysicalCell data hclean howner hnonescape hne A epsilon i
      ≤ᵐ[mu] physicalCell data hclean howner hnonescape hne A epsilon i :=
    Filter.Eventually.of_forall (fun _ hz =>
      firstPhysicalCell_subset_cell data hclean howner hnonescape hne A epsilon i hz)
  have hmono := setIntegral_mono_set hInt.integrableOn hNonneg hSub
  have hpow : 0 ≤ epsilon ^ Module.finrank ℝ
      (fderiv ℝ data.forward (A.anchored.center i : NSRSAmbient d)).toLinearMap.range :=
    pow_nonneg hepsilon.le _
  exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hmono hpow)).trans hbudget

/-- One measurable physical union inherits the one promoted gap tail. -/
theorem physicalUnion_likelihood_le_one_exponential
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (himage : ∀ i, MeasurableSet
      (physicalCell data hclean howner hnonescape hne A epsilon i)) :
    (∫ z in allRawCemeteryPhysicalPoints data hclean howner hnonescape hne A epsilon,
      residualGaussianLikelihood data epsilon z ∂mu) ≤
      Real.exp (-(Classical.choose hnonescape ^ 2 / (2 * epsilon ^ 2))) := by
  have hmeas : MeasurableSet
      (allRawCemeteryPhysicalPoints data hclean howner hnonescape hne A epsilon) :=
    MeasurableSet.iUnion himage
  have hInt : Integrable (residualGaussianLikelihood data epsilon) mu := by
    rw [residualGaussianLikelihood_eq_energyGapLikelihood]
    exact integrable_energyGapLikelihood mu (measurable_residualEnergy data hclean)
      (residualEnergy_nonneg data) hepsilon
  have hNonneg : 0 ≤ᵐ[mu.restrict
      (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ]
      residualGaussianLikelihood data epsilon :=
    Filter.Eventually.of_forall (fun z =>
      (residualGaussianLikelihood_nonneg_le_one data hepsilon z).1)
  have hSub : allRawCemeteryPhysicalPoints data hclean howner hnonescape hne A epsilon
      ≤ᵐ[mu] (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ :=
    Filter.Eventually.of_forall (fun _ hz =>
      allRawCemeteryPhysicalPoints_subset_gap
        data hclean howner hnonescape hne A epsilon hz)
  have hmono := setIntegral_mono_set hInt.integrableOn hNonneg hSub
  exact hmono.trans (physical_gap_likelihood_le_one_exponential
    data hclean howner hnonescape hne mu hepsilon)

/-- Countable reassembly is exact only after the physical images have been
disjointified.  The resulting shares inherit one common exponential tail. -/
theorem tsum_firstPhysicalCell_likelihood_le_one_exponential
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (himage : ∀ i, MeasurableSet
      (physicalCell data hclean howner hnonescape hne A epsilon i)) :
    (∑' i, ∫ z in firstPhysicalCell data hclean howner hnonescape hne A epsilon i,
      residualGaussianLikelihood data epsilon z ∂mu) ≤
      Real.exp (-(Classical.choose hnonescape ^ 2 / (2 * epsilon ^ 2))) := by
  have hInt : Integrable (residualGaussianLikelihood data epsilon) mu := by
    rw [residualGaussianLikelihood_eq_energyGapLikelihood]
    exact integrable_energyGapLikelihood mu (measurable_residualEnergy data hclean)
      (residualEnergy_nonneg data) hepsilon
  have hreassemble := integral_iUnion
    (measurableSet_firstPhysicalCell data hclean howner hnonescape hne A epsilon himage)
    (pairwise_disjoint_firstPhysicalCell data hclean howner hnonescape hne A epsilon)
    hInt.integrableOn
  rw [union_firstPhysicalCell] at hreassemble
  rw [← hreassemble]
  exact physicalUnion_likelihood_le_one_exponential
    data hclean howner hnonescape hne A mu hepsilon himage

end
end VPSP.N1N2RawTubeCemeteryOneTimePhysical20260926

#print axioms VPSP.N1N2RawTubeCemeteryOneTimePhysical20260926.union_firstPhysicalCell
#print axioms VPSP.N1N2RawTubeCemeteryOneTimePhysical20260926.physicalUnion_likelihood_le_one_exponential
#print axioms VPSP.N1N2RawTubeCemeteryOneTimePhysical20260926.firstPhysicalCell_normalized_le_finiteNoiseCellMass
#print axioms VPSP.N1N2RawTubeCemeteryOneTimePhysical20260926.tsum_firstPhysicalCell_likelihood_le_one_exponential
