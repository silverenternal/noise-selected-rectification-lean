import Research.NoiseSelectedRectification.P2NSRSFinitePhysicalBaseOneTimeCharge

/-!
# Countable physical-base area aggregation

This is the countable G2-1 bookkeeping step available before a nonlinear
coarea theorem.  A Borel rectangle family is first disjointified against the
one physical allocation.  Its literal target-fibre bases then form a Borel,
pairwise-disjoint countable family.  Consequently, any supplied local area
identification reassembles exactly into one physical-base area charge.

The local area identification is a premise.  In particular this module does
not identify a coordinate-section measure with Hausdorff area and does not
claim an ambient coarea formula.
-/

namespace VPSP.P2NSRSCountablePhysicalBaseAreaAggregation

open MeasureTheory Set
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSPhysicalBaseIncidence
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.P2NSRSAllocatedRectangleIntersection
open VPSP.P2NSRSFinitePhysicalBaseOneTimeCharge

noncomputable section

/-- The literal physical base of an allocated region restricted by an
arbitrary countable rectangle union is exactly the union of the disjointified
allocated rectangle bases. -/
theorem canonicalOwnedPhysicalBase_restrictedAllocation_eq_iUnion_rectanglePieces
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (rectangle : ℕ → Set (NSRSAmbient d)) :
    canonicalOwnedPhysicalBase data
      (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne ∩ ⋃ n, rectangle n) =
      ⋃ n, canonicalOwnedPhysicalBase data
        (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n) := by
  ext z
  constructor
  · rintro ⟨⟨hzallocated, hzrectangle⟩, hzzero⟩
    rw [← iUnion_disjointifyCover_eq rectangle] at hzrectangle
    rcases Set.mem_iUnion.1 hzrectangle with ⟨n, hzn⟩
    exact Set.mem_iUnion.2 ⟨n, ⟨⟨hzallocated, hzn⟩, hzzero⟩⟩
  · intro hz
    rcases Set.mem_iUnion.1 hz with ⟨n, hzn⟩
    exact ⟨⟨hzn.1.1, Set.mem_iUnion.2 ⟨n, hzn.1.2.1⟩⟩, hzn.2⟩

/-- Countably many Borel allocated rectangle pieces charge the literal
physical base exactly once under every fixed measure.  This is a genuine
countable additivity statement, not a finite-head approximation. -/
theorem measure_canonicalOwnedPhysicalBase_restrictedAllocation_eq_tsum_rectanglePieces
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (rectangle : ℕ → Set (NSRSAmbient d))
    (hrectangle : ∀ n, MeasurableSet (rectangle n))
    (physicalBaseMeasure : Measure (NSRSAmbient d)) :
    physicalBaseMeasure (canonicalOwnedPhysicalBase data
      (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne ∩ ⋃ n, rectangle n)) =
      ∑' n, physicalBaseMeasure (canonicalOwnedPhysicalBase data
        (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n)) := by
  rw [canonicalOwnedPhysicalBase_restrictedAllocation_eq_iUnion_rectanglePieces
    data hclean howner hnonescape hne rectangle]
  apply measure_iUnion
  · exact pairwiseDisjoint_canonicalOwnedPhysicalBase_nearLevelAllocatedRectanglePiece
      data hclean howner hnonescape hne rectangle
  · intro n
    exact measurableSet_canonicalOwnedPhysicalBase data hclean
      (measurableSet_nearLevelAllocatedRectanglePiece
        data hclean howner hnonescape hne rectangle hrectangle n)

/-- A supplied local area/coarea identification on each Borel physical-base
piece reassembles into the exact area of the full restricted physical base.
The premise `hlocal_area` is deliberately retained: establishing it for
Hausdorff area is the nonlinear G2-1 geometric task, while this theorem
eliminates the separate countable-overlap and one-time-charge issue. -/
theorem physicalBaseArea_eq_tsum_of_local_area_identifications
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (rectangle : ℕ → Set (NSRSAmbient d))
    (hrectangle : ∀ n, MeasurableSet (rectangle n))
    (physicalBaseArea : Measure (NSRSAmbient d))
    (localArea : ℕ → ℝ≥0∞)
    (hlocal_area : ∀ n, physicalBaseArea (canonicalOwnedPhysicalBase data
      (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n)) = localArea n) :
    physicalBaseArea (canonicalOwnedPhysicalBase data
      (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne ∩ ⋃ n, rectangle n)) =
      ∑' n, localArea n := by
  rw [measure_canonicalOwnedPhysicalBase_restrictedAllocation_eq_tsum_rectanglePieces
    data hclean howner hnonescape hne rectangle hrectangle physicalBaseArea]
  simp_rw [hlocal_area]

end

end VPSP.P2NSRSCountablePhysicalBaseAreaAggregation

#print axioms VPSP.P2NSRSCountablePhysicalBaseAreaAggregation.canonicalOwnedPhysicalBase_restrictedAllocation_eq_iUnion_rectanglePieces
#print axioms VPSP.P2NSRSCountablePhysicalBaseAreaAggregation.measure_canonicalOwnedPhysicalBase_restrictedAllocation_eq_tsum_rectanglePieces
#print axioms VPSP.P2NSRSCountablePhysicalBaseAreaAggregation.physicalBaseArea_eq_tsum_of_local_area_identifications
