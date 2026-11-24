import Research.NoiseSelectedRectification.P2ActualPhysicalIntrinsicLimit
import Research.NoiseSelectedRectification.P2NSRSPromotedComplementTail

/-!
# Physical-cell identification bridge for the second-stage posterior route

This file contains only the exact set-identification middleware needed to
feed a genuine physical rectangle limit into the promoted posterior-tail
theorem.  The equality between a local physical rectangle and an existing
allocation cell is kept as an explicit geometric premise; no cover or
remainder identification is inferred from a shared index.
-/

namespace VPSP.P2NSRSPhysicalIntrinsicEvidenceBridge

open Filter Topology MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P1EnergyGapPosteriorTail

noncomputable section

/-- A normalized limit proved on a genuine physical rectangle transfers to
the exact promoted allocation cell once literal set equality is supplied.
The posterior conclusion is then the existing genuine finite-noise result,
with no proxy measure and no second allocation.
-/
theorem promotedComplement_posteriorWeight_tendsto_zero_of_physicalRectangle_limit
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (n q : ℕ) (L : ℝ) (hL : 0 < L)
    (S : Set (NSRSAmbient d)) (hS : MeasurableSet S)
    (hcell : S = nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n)
    (hlimit : Tendsto (fun epsilon : ℝ =>
      (∫ x in S, residualGaussianLikelihood data epsilon x ∂mu) /
        epsilon ^ q)
      (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    Tendsto
      (fun epsilon : ℝ => energyGapPosteriorRegionWeight mu
        (residualEnergy data) epsilon
        (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply promotedComplement_posteriorWeight_tendsto_zero_of_rescaled_limit
    data hclean howner hnonescape hne mu n q L hL
  simpa [hcell] using hlimit

end
end VPSP.P2NSRSPhysicalIntrinsicEvidenceBridge

#print axioms VPSP.P2NSRSPhysicalIntrinsicEvidenceBridge.promotedComplement_posteriorWeight_tendsto_zero_of_physicalRectangle_limit
