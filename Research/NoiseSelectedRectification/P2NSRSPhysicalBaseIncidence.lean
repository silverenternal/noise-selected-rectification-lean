import Research.NoiseSelectedRectification.P2NSRSCanonicalNormalTangentSections

/-!
# Derived physical-base incidence for canonical NSR-S subcells

For one Borel subcell of an already owned canonical COV source, the literal
target-fibre portion has a Borel physical representative and its tangent
footprint at the frozen target normal coordinate is exactly its chart image.

This is the smallest physical/base incidence statement derivable from the
present clean and ownership API.  It concerns the zero-normal physical base.
It supplies no containment or charge estimate for nonzero normal sections,
which is the remaining G1-2 refinement theorem.
-/

namespace VPSP.P2NSRSPhysicalBaseIncidence

open MeasureTheory Set
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSCleanStratumCompatibility VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P2NSRSCanonicalCellCover
open VPSP.P2NSRSCanonicalNormalTangentSections

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- The literal physical base carried by one refined ambient subcell. -/
def canonicalOwnedPhysicalBase
    (data : NSRSFibreSkeleton d m ι) (cell : Set (NSRSAmbient d)) :
    Set (NSRSAmbient d) :=
  cell ∩ {z | data.forward z = data.target}

/-- The tangent-base footprint of a refined subcell at its frozen target
normal coordinate. -/
def canonicalOwnedBaseFootprint
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (x : NSRSAmbient d)
    (cell : Set (NSRSAmbient d)) :
    Set ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) :=
  canonicalOwnedTangentSection data hclean x
    (derivativeRangeProjection (fderiv ℝ data.forward x) (data.forward x)) cell

/-- The refined physical base is Borel whenever its ambient subcell is
Borel.  This uses the actual clean residual, not a declared stratum label. -/
theorem measurableSet_canonicalOwnedPhysicalBase
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) {cell : Set (NSRSAmbient d)}
    (hcell : MeasurableSet cell) :
    MeasurableSet (canonicalOwnedPhysicalBase data cell) := by
  unfold canonicalOwnedPhysicalBase
  exact hcell.inter (isClosed_singleton.preimage hclean.1.continuous).measurableSet

/-- The physical base has an exact, realized incidence with its tangent
footprint.  Thus each footprint point is represented by a literal target
point in the same refined ambient subcell, and every such physical point
contributes its actual frozen-chart tangent coordinate. -/
theorem mem_canonicalOwnedBaseFootprint_iff_exists_physicalBase
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (x : data.stratum alpha) (r c : ℝ)
    (hcertificate : IsCanonicalOwnedCOVCell data hclean alpha x r c)
    {cell : Set (NSRSAmbient d)}
    (hsub : cell ⊆ localCOVCellSource (x : NSRSAmbient d) r)
    (t : (fderiv ℝ (derivativeRangeResidual data.forward (x : NSRSAmbient d))
      (x : NSRSAmbient d)).toLinearMap.ker) :
    t ∈ canonicalOwnedBaseFootprint data hclean (x : NSRSAmbient d) cell ↔
      ∃ z ∈ canonicalOwnedPhysicalBase data cell,
        (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)).symm
          (localCOVCellChart data hclean (x : NSRSAmbient d)
            (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)) z) =
          (derivativeRangeProjection (fderiv ℝ data.forward (x : NSRSAmbient d))
            (data.forward (x : NSRSAmbient d)), t) := by
  rw [canonicalOwnedBaseFootprint, mem_base_canonicalOwnedTangentSection_iff
    data hclean howner alpha x r c hcertificate hsub]
  constructor
  · rintro ⟨z, hzcell, hzforward, hcoordinate⟩
    exact ⟨z, ⟨hzcell, hzforward⟩, hcoordinate⟩
  · rintro ⟨z, ⟨hzcell, hzforward⟩, hcoordinate⟩
    exact ⟨z, hzcell, hzforward, hcoordinate⟩

/-- The physical-base incidence is usable as a Borel base interface: the
base footprint itself is Borel in the frozen tangent coordinate. -/
theorem measurableSet_canonicalOwnedBaseFootprint
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (x : data.stratum alpha) (r c : ℝ)
    (hcertificate : IsCanonicalOwnedCOVCell data hclean alpha x r c)
    {cell : Set (NSRSAmbient d)}
    (hcell : MeasurableSet cell)
    (hsub : cell ⊆ localCOVCellSource (x : NSRSAmbient d) r) :
    MeasurableSet (canonicalOwnedBaseFootprint data hclean (x : NSRSAmbient d) cell) := by
  exact measurableSet_canonicalOwnedTangentSection data hclean howner alpha x r c
    hcertificate _ hcell hsub

end
end VPSP.P2NSRSPhysicalBaseIncidence

#print axioms VPSP.P2NSRSPhysicalBaseIncidence.measurableSet_canonicalOwnedPhysicalBase
#print axioms VPSP.P2NSRSPhysicalBaseIncidence.mem_canonicalOwnedBaseFootprint_iff_exists_physicalBase
#print axioms VPSP.P2NSRSPhysicalBaseIncidence.measurableSet_canonicalOwnedBaseFootprint
