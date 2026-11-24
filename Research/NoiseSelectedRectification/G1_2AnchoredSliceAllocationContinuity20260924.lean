import Research.NoiseSelectedRectification.G1_2FloorRefinedAnchoredSliceAllocation20260923
import Research.NoiseSelectedRectification.P2ActualBochnerSliceArea
import Research.NoiseSelectedRectification.G1_2JointRefinementPreimageMeasurability20260924

/-!
# Continuous anchored slice-allocation interface

The parameterized G1-2 area constructor deliberately exports only Borel
actual-slice cells.  This file records the smallest additional datum required
by an anchored/canonical joint refinement: continuity of the very actual slice
on each returned tangent cell.  It gives a checked packaging theorem from
local closed-ball certificates, but does not claim that the older constructor
retains compatible radius witnesses.
-/

namespace VPSP.G1_2AnchoredSliceAllocationContinuity20260924

open Set Topology MeasureTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2ActualTangentSliceArea VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.G1_2ZeroFibreAnchoredSliceAllocation20260923
open VPSP.G1_2FloorRefinedAnchoredSliceAllocation20260923

noncomputable section

/-- A floor-refined anchored allocation with the exact continuity datum needed
for Borel pullback along each returned actual slice.  No canonical allocation
or anchored/canonical bridge is included. -/
structure ContinuousFloorRefinedAnchoredSliceAllocation
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) where
  allocation : FloorRefinedAnchoredSliceAllocation data hclean
  continuousOn_actualZeroSlice : ∀ i, ContinuousOn
    (actualZeroSlice data hclean (allocation.anchored.center i : NSRSAmbient d))
    (allocation.anchored.tangentCell i)

/-- A local closed-ball continuity witness can be retained by a returned
anchored allocation once that allocation also exports containment of every
returned cell in the corresponding certified ball. -/
def continuousFloorRefinedAnchoredSliceAllocation_of_closedBall
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (A : FloorRefinedAnchoredSliceAllocation data hclean)
    (radius : ℕ → ℝ)
    (_hradius : ∀ i, 0 < radius i)
    (hcell : ∀ i, A.anchored.tangentCell i ⊆ Metric.closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) (A.anchored.center i : NSRSAmbient d)
        (A.anchored.center i : NSRSAmbient d)).snd
      (radius i))
    (hcontinuous : ∀ i, ContinuousOn
      (actualZeroSlice data hclean (A.anchored.center i : NSRSAmbient d))
      (Metric.closedBall
        (euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) (A.anchored.center i : NSRSAmbient d)
          (A.anchored.center i : NSRSAmbient d)).snd
        (radius i))) :
    ContinuousFloorRefinedAnchoredSliceAllocation data hclean :=
  { allocation := A
    continuousOn_actualZeroSlice := fun i => (hcontinuous i).mono (hcell i) }

/-- The continuity payload has precisely the shape required by the existing
joint-refinement Borel-preimage atom. -/
theorem tangent_inter_preimage_measurable
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation data hclean)
    (piece : ℕ → Set (NSRSAmbient d))
    (hpiece : ∀ k, MeasurableSet (piece k)) (i k : ℕ) :
    MeasurableSet
      (A.allocation.anchored.tangentCell i ∩
        (actualZeroSlice data hclean (A.allocation.anchored.center i : NSRSAmbient d)) ⁻¹'
          piece k) := by
  exact VPSP.G1_2JointRefinementPreimageMeasurability20260924.measurableSet_inter_preimage_of_continuousOn
      (A.allocation.anchored.tangentCell i)
      (A.allocation.anchored.tangent_measurable i)
      (actualZeroSlice data hclean (A.allocation.anchored.center i : NSRSAmbient d))
      (A.continuousOn_actualZeroSlice i) (piece k) (hpiece k)

end
end VPSP.G1_2AnchoredSliceAllocationContinuity20260924

#check VPSP.G1_2AnchoredSliceAllocationContinuity20260924.continuousFloorRefinedAnchoredSliceAllocation_of_closedBall
#print axioms VPSP.G1_2AnchoredSliceAllocationContinuity20260924.tangent_inter_preimage_measurable
