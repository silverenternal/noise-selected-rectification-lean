import Research.NoiseSelectedRectification.N1N2CertifiedNormalTubeIncidence20260926
import Research.NoiseSelectedRectification.P2NSRSPromotedComplementTail

/-!
# Residual-energy gate on the actual N1 raw-tube cemetery

The promoted N2 complement has one F-side residual barrier.  The raw-tube
cemetery maps into exactly that physical complement, so the barrier and
Gaussian likelihood bound hold at each of its actual inverse-chart points.
The physical gap already has a single integrated estimate under a probability
prior.  Equality between the N1 raw-coordinate integral and that physical
integral requires a separate COV theorem on their common measurable domain.
-/

namespace VPSP.N1N2RawTubeCemeteryEnergyGate20260926

open MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPromotedComplementTail
open VPSP.N1CertifiedRadiusAnchoredAllocation20260925
open VPSP.N1N2CertifiedNormalTubeIncidence20260926

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]
  (data : NSRSFibreSkeleton d m ι)
  (hclean : HasCleanStratumCompatibility data)
  (howner : HasLocalStratumOwnership data)
  (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
  (hne : data.zeroFibre.Nonempty)
  (A : CertifiedRadiusAnchoredSliceAllocation data hclean)

/-- Every raw cemetery point maps into the one promoted physical gap. -/
theorem rawTubeCemetery_physicalPoint_mem_gap
    (i : ℕ) (epsilon : ℝ)
    {p : P2ActualFullRectangleDCT.RawCoordinate data
      (A.anchored.center i : NSRSAmbient d)}
    (hp : p ∈ rawTubeCemetery data hclean howner hnonescape hne A i epsilon) :
    rawNormalPhysicalPoint data hclean A i epsilon p ∈
      (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ :=
  hp.2

theorem rawTubeCemetery_physicalImage_subset_gap (i : ℕ) (epsilon : ℝ) :
    rawNormalPhysicalPoint data hclean A i epsilon ''
      rawTubeCemetery data hclean howner hnonescape hne A i epsilon ⊆
        (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ := by
  rintro z ⟨p, hp, rfl⟩
  exact rawTubeCemetery_physicalPoint_mem_gap
    data hclean howner hnonescape hne A i epsilon hp

/-- The union over every certified N1 chart still lands in the *one* N2
physical gap.  It does not turn the raw-coordinate integrals into a physical
posterior integral; no raw-to-physical COV is used here. -/
def allRawCemeteryPhysicalPoints (epsilon : ℝ) : Set (NSRSAmbient d) :=
  ⋃ i, rawNormalPhysicalPoint data hclean A i epsilon ''
    rawTubeCemetery data hclean howner hnonescape hne A i epsilon

theorem allRawCemeteryPhysicalPoints_subset_gap (epsilon : ℝ) :
    allRawCemeteryPhysicalPoints data hclean howner hnonescape hne A epsilon ⊆
      (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ := by
  intro z hz
  rcases Set.mem_iUnion.mp hz with ⟨i, hi⟩
  exact rawTubeCemetery_physicalImage_subset_gap
    data hclean howner hnonescape hne A i epsilon hi

/-- The explicit near-level threshold lower-bounds the actual residual
energy of every inverse point belonging to the raw-tube cemetery. -/
theorem rawTubeCemetery_residualEnergy_ge_level_sq
    (i : ℕ) (epsilon : ℝ)
    {p : P2ActualFullRectangleDCT.RawCoordinate data
      (A.anchored.center i : NSRSAmbient d)}
    (hp : p ∈ rawTubeCemetery data hclean howner hnonescape hne A i epsilon) :
    Classical.choose hnonescape ^ 2 ≤
      residualEnergy data (rawNormalPhysicalPoint data hclean A i epsilon p) := by
  exact residual_sq_lower_bound_outside_nearLevelCanonicalAllocatedRegion
    data hclean howner hnonescape hne
    (rawTubeCemetery_physicalPoint_mem_gap
      data hclean howner hnonescape hne A i epsilon hp)

/-- Pointwise exponential suppression on the same physical point and noise
parameter as N1's normal-rescaled likelihood. -/
theorem rawTubeCemetery_likelihood_le_gap_exponential
    (i : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    {p : P2ActualFullRectangleDCT.RawCoordinate data
      (A.anchored.center i : NSRSAmbient d)}
    (hp : p ∈ rawTubeCemetery data hclean howner hnonescape hne A i epsilon) :
    residualGaussianLikelihood data epsilon
      (rawNormalPhysicalPoint data hclean A i epsilon p) ≤
        Real.exp (-(Classical.choose hnonescape ^ 2 / (2 * epsilon ^ 2))) := by
  exact residualGaussianLikelihood_le_outside_nearLevelCanonicalAllocatedRegion
    data hclean howner hnonescape hne hepsilon
    (rawTubeCemetery_physicalPoint_mem_gap
      data hclean howner hnonescape hne A i epsilon hp)

/-- The target physical gap has one global integrated estimate.  This is
independent of the number of N1 cells and of their raw coordinate maps. -/
theorem physical_gap_likelihood_le_one_exponential
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ z in (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ,
      residualGaussianLikelihood data epsilon z ∂mu) ≤
      Real.exp (-(Classical.choose hnonescape ^ 2 / (2 * epsilon ^ 2))) :=
  setIntegral_residualGaussianLikelihood_le_promoted_gap_exponential
    data hclean howner hnonescape hne mu hepsilon

end
end VPSP.N1N2RawTubeCemeteryEnergyGate20260926

#print axioms VPSP.N1N2RawTubeCemeteryEnergyGate20260926.rawTubeCemetery_physicalImage_subset_gap
#print axioms VPSP.N1N2RawTubeCemeteryEnergyGate20260926.allRawCemeteryPhysicalPoints_subset_gap
#print axioms VPSP.N1N2RawTubeCemeteryEnergyGate20260926.rawTubeCemetery_residualEnergy_ge_level_sq
#print axioms VPSP.N1N2RawTubeCemeteryEnergyGate20260926.rawTubeCemetery_likelihood_le_gap_exponential
#print axioms VPSP.N1N2RawTubeCemeteryEnergyGate20260926.physical_gap_likelihood_le_one_exponential
