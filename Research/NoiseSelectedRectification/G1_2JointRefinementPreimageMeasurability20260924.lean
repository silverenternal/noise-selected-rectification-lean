import Research.NoiseSelectedRectification.G1_2FloorRefinedAnchoredSliceAllocation20260923
import Research.NoiseSelectedRectification.P2NSRSNearLevelFrozenGramInterface

/-!
# Measurability interface for anchored/canonical joint refinement

A joint refinement of an anchored zero-slice allocation by Borel canonical
pieces needs Borel tangent cells of the form `T(i,k)`.  This file proves the
purely measure-theoretic implication from a continuity certificate *on each
returned anchored tangent cell*.  It deliberately does not manufacture that
certificate from the current allocation API, and it does not construct an
anchored/canonical bridge.
-/

namespace VPSP.G1_2JointRefinementPreimageMeasurability20260924

open Set Topology MeasureTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2ActualTangentSliceArea
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.G1_2FloorRefinedAnchoredSliceAllocation20260923

noncomputable section

/-- A continuous map on a Borel domain pulls a Borel target back to a Borel
subset of that domain.  The conclusion is phrased in ambient-domain form,
which is the form required for a tangent-cell refinement. -/
theorem measurableSet_inter_preimage_of_continuousOn
    {α β : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    (s : Set α) (hs : MeasurableSet s) (f : α → β) (hf : ContinuousOn f s)
    (t : Set β) (ht : MeasurableSet t) :
    MeasurableSet (s ∩ f ⁻¹' t) := by
  let g : s → β := s.restrict f
  have hg : Continuous g := continuousOn_iff_continuous_restrict.mp hf
  have hgm : Measurable g := hg.measurable
  have hpre : MeasurableSet (g ⁻¹' t) := ht.preimage hgm
  have himage : MeasurableSet ((↑) '' (g ⁻¹' t : Set s) : Set α) :=
    hs.subtype_image hpre
  rw [show ((↑) '' (g ⁻¹' t : Set s) : Set α) = s ∩ f ⁻¹' t by
    ext x
    simp [g, and_comm]] at himage
  exact himage

/-- The exact missing tangent-preimage measurability premise for the proposed
`(i,k)` joint refinement follows from continuity on each *returned* anchored
cell.  This is conditional: current parameterized affine allocation results
export `tangent_measurable`, but not `continuousOn_actualSlice`. -/
theorem anchored_tangent_inter_preimage_measurable_of_continuousOn
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (A : FloorRefinedAnchoredSliceAllocation data hclean)
    (canonicalPiece : ℕ → Set (NSRSAmbient d))
    (hcanonicalPiece : ∀ k, MeasurableSet (canonicalPiece k))
    (hcontinuous : ∀ i, ContinuousOn
      (actualZeroSlice data hclean (A.anchored.center i : NSRSAmbient d))
      (A.anchored.tangentCell i))
    (i k : ℕ) :
    MeasurableSet
      (A.anchored.tangentCell i ∩
        (actualZeroSlice data hclean (A.anchored.center i : NSRSAmbient d)) ⁻¹'
          canonicalPiece k) := by
  exact measurableSet_inter_preimage_of_continuousOn
    (A.anchored.tangentCell i) (A.anchored.tangent_measurable i)
    (actualZeroSlice data hclean (A.anchored.center i : NSRSAmbient d))
    (hcontinuous i) (canonicalPiece k) (hcanonicalPiece k)


/-- The preceding conditional interface applies directly to the Borel canonical
allocated stratum slices.  Hence Borelness of the canonical target is already
available; continuity on the returned anchored cell is the remaining premise.
This contains no assertion that such continuity is currently exported. -/
theorem anchored_tangent_inter_canonicalSlice_measurable_of_continuousOn
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (A : FloorRefinedAnchoredSliceAllocation data hclean)
    (hcontinuous : ∀ i, ContinuousOn
      (actualZeroSlice data hclean (A.anchored.center i : NSRSAmbient d))
      (A.anchored.tangentCell i))
    (i k : ℕ) :
    MeasurableSet
      (A.anchored.tangentCell i ∩
        (actualZeroSlice data hclean (A.anchored.center i : NSRSAmbient d)) ⁻¹'
          nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne k) := by
  exact anchored_tangent_inter_preimage_measurable_of_continuousOn
    data hclean A
    (nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne)
    (measurableSet_nearLevelCanonicalAllocatedStratumSlice
      data hclean howner hnonescape hne)
    hcontinuous i k

end
end VPSP.G1_2JointRefinementPreimageMeasurability20260924

#print axioms VPSP.G1_2JointRefinementPreimageMeasurability20260924.measurableSet_inter_preimage_of_continuousOn
#print axioms VPSP.G1_2JointRefinementPreimageMeasurability20260924.anchored_tangent_inter_preimage_measurable_of_continuousOn
#print axioms VPSP.G1_2JointRefinementPreimageMeasurability20260924.anchored_tangent_inter_canonicalSlice_measurable_of_continuousOn
