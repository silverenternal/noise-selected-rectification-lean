import Research.NoiseSelectedRectification.P2NSRSAllocatedPieceZeroFibreRestriction
import Research.NoiseSelectedRectification.P2ActualZeroSliceLiteralHausdorff

/-!
# A genuine one-rectangle zero-slice realization

The ambient promoted allocation cannot in general be a zero-slice image.
There is nevertheless a concrete local case which is fully derivable from
the existing NSR-S chart API.  Start with a *closed* subcell of one actual
zero slice and use its physical image itself as the first rectangle of a
countable rectangle family (all later rectangles are empty).  Since the
image lies in the literal zero fibre, the promoted allocation contains it.
Consequently its allocated physical base is exactly that actual slice image.

This is a real local rectangle, with Borel ambient image and the checked
Hausdorff formula.  It does not say that arbitrary pre-existing ambient
rectangles, which contain normal points, have this property.
-/

namespace VPSP.P2NSRSSingleActualZeroSliceRectangle

open MeasureTheory Set Metric
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion VPSP.P2NSRSPhysicalBaseIncidence
open VPSP.P2NSRSAllocatedRectangleIntersection
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2ActualInverseTangentJacobian
open VPSP.P2ActualTangentSliceArea VPSP.P2ActualZeroSliceLiteralHausdorff

noncomputable section

/-- A countable rectangle family with exactly one nonempty actual zero-slice
rectangle. -/
def singleActualZeroSliceRectangle
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (cell : Set ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)) :
    ℕ → Set (NSRSAmbient d) :=
  fun i => if i = 0 then actualZeroSlice data hclean x '' cell else ∅

theorem singleActualZeroSliceRectangle_zero
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (cell : Set ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)) :
    singleActualZeroSliceRectangle data hclean x cell 0 = actualZeroSlice data hclean x '' cell := by
  simp [singleActualZeroSliceRectangle]

theorem singleActualZeroSliceRectangle_succ
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (cell : Set ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    (i : ℕ) :
    singleActualZeroSliceRectangle data hclean x cell (i + 1) = ∅ := by
  simp [singleActualZeroSliceRectangle]

/-- The only nonempty member of the local slice family survives the canonical
disjointification unchanged. -/
theorem disjointifyCover_singleActualZeroSliceRectangle_zero
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (cell : Set ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)) :
    disjointifyCover (singleActualZeroSliceRectangle data hclean x cell) 0 =
      actualZeroSlice data hclean x '' cell := by
  simp [disjointifyCover, singleActualZeroSliceRectangle]

/-- The single actual slice family is Borel as soon as its sole image is
Borel. -/
theorem measurableSet_singleActualZeroSliceRectangle
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (cell : Set ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    (himage : MeasurableSet (actualZeroSlice data hclean x '' cell)) :
    ∀ i, MeasurableSet (singleActualZeroSliceRectangle data hclean x cell i) := by
  intro i
  by_cases hi : i = 0
  · subst i
    simpa [singleActualZeroSliceRectangle] using himage
  · simp [singleActualZeroSliceRectangle, hi]

/-- If a slice image lies in the literal fibre, its promoted allocated
rectangle has exactly that image as physical base.  The key allocation
inclusion is derived from `zeroFibre_subset_nearLevelCanonicalAllocatedRegion`;
it is not an added cover hypothesis. -/
theorem canonicalOwnedPhysicalBase_singleActualZeroSliceRectangle_zero
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (x : NSRSAmbient d)
    (cell : Set ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    (hzero : actualZeroSlice data hclean x '' cell ⊆ data.zeroFibre) :
    canonicalOwnedPhysicalBase data
      (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne
        (singleActualZeroSliceRectangle data hclean x cell) 0) =
      actualZeroSlice data hclean x '' cell := by
  ext z
  constructor
  · intro hz
    exact hz.1.2.1
  · intro hz
    have hzzero := hzero hz
    have hzregion : z ∈ nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne :=
      zeroFibre_subset_nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne hzzero
    refine ⟨⟨hzregion, ?_⟩, ?_⟩
    · rw [disjointifyCover_singleActualZeroSliceRectangle_zero data hclean x cell]
      exact hz
    · change data.forward z = data.target
      exact sub_eq_zero.mp hzzero

/-- The same local rectangle also gives an exact one-term reassembly of the
physical base of the restricted allocation.  Thus the positive bridge is
already compatible with the countable aggregation API, rather than merely a
statement about an isolated allocated piece. -/
theorem canonicalOwnedPhysicalBase_singleActualZeroSliceRectangle_iUnion
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (x : NSRSAmbient d)
    (cell : Set ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    (hzero : actualZeroSlice data hclean x '' cell ⊆ data.zeroFibre) :
    canonicalOwnedPhysicalBase data
      (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne ∩
        ⋃ i, singleActualZeroSliceRectangle data hclean x cell i) =
      actualZeroSlice data hclean x '' cell := by
  ext z
  constructor
  · rintro ⟨⟨_hzregion, hzrect⟩, _hztarget⟩
    rcases Set.mem_iUnion.1 hzrect with ⟨i, hzi⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simpa [singleActualZeroSliceRectangle] using hzi
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hi)
      simp [singleActualZeroSliceRectangle] at hzi
  · intro hz
    have hzzero := hzero hz
    have hzregion : z ∈ nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne :=
      zeroFibre_subset_nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne hzzero
    refine ⟨⟨hzregion, Set.mem_iUnion.2 ⟨0, ?_⟩⟩, ?_⟩
    · simpa [singleActualZeroSliceRectangle] using hz
    · change data.forward z = data.target
      exact sub_eq_zero.mp hzzero

/-- A closed subcell of one genuine owned NSR-S zero slice gives a Borel
allocated rectangle whose physical base is exactly the actual image and whose
area is the established normal-Gram integral.  This is the concrete positive
base-image bridge available from the current chart API. -/
theorem exists_singleActualZeroSliceRectangle_physicalBase_area
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (alpha : ι) (x : data.stratum alpha) :
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) (x : NSRSAmbient d)
    let n := Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward (x : NSRSAmbient d))
        (x : NSRSAmbient d)).toLinearMap.ker
    ∃ r > 0, ∀ cell ⊆ closedBall p0.snd r, IsClosed cell →
      (∀ i, MeasurableSet (singleActualZeroSliceRectangle data hclean (x : NSRSAmbient d) cell i)) ∧
      canonicalOwnedPhysicalBase data
        (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne
          (singleActualZeroSliceRectangle data hclean (x : NSRSAmbient d) cell) 0) =
        actualZeroSlice data hclean (x : NSRSAmbient d) '' cell ∧
      Measure.euclideanHausdorffMeasure n
        (canonicalOwnedPhysicalBase data
          (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne
            (singleActualZeroSliceRectangle data hclean (x : NSRSAmbient d) cell) 0)) =
        ∫⁻ t in cell, ENNReal.ofReal
          (normalGramFactor (actualTangentMap data hclean (x : NSRSAmbient d)
            (p0.fst, t))) ∂(Measure.euclideanHausdorffMeasure n) ∧
      Measure.euclideanHausdorffMeasure n
        (canonicalOwnedPhysicalBase data
          (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne ∩
            ⋃ i, singleActualZeroSliceRectangle data hclean (x : NSRSAmbient d) cell i)) =
        ∫⁻ t in cell, ENNReal.ofReal
          (normalGramFactor (actualTangentMap data hclean (x : NSRSAmbient d)
            (p0.fst, t))) ∂(Measure.euclideanHausdorffMeasure n) := by
  dsimp only
  obtain ⟨r, hr, hlocal⟩ :=
    exists_owned_actualZeroSlice_closedCell_literal_fibre_borel_hausdorff
      data hclean howner alpha x
  refine ⟨r, hr, ?_⟩
  intro cell hcell hclosed
  obtain ⟨_hcompact, himage, htarget, harea⟩ := hlocal cell hcell hclosed
  have hzero : actualZeroSlice data hclean (x : NSRSAmbient d) '' cell ⊆ data.zeroFibre := by
    intro z hz
    change data.residual z = 0
    change data.forward z - data.target = 0
    exact sub_eq_zero.mpr (htarget hz)
  have hbase := canonicalOwnedPhysicalBase_singleActualZeroSliceRectangle_zero
    data hclean howner hnonescape hne (x : NSRSAmbient d) cell hzero
  have hreassembly := canonicalOwnedPhysicalBase_singleActualZeroSliceRectangle_iUnion
    data hclean howner hnonescape hne (x : NSRSAmbient d) cell hzero
  refine ⟨measurableSet_singleActualZeroSliceRectangle data hclean (x : NSRSAmbient d)
    cell himage, hbase, ?_, ?_⟩
  · rw [hbase]
    exact harea
  · rw [hreassembly]
    exact harea

end
end VPSP.P2NSRSSingleActualZeroSliceRectangle

#print axioms VPSP.P2NSRSSingleActualZeroSliceRectangle.canonicalOwnedPhysicalBase_singleActualZeroSliceRectangle_zero
#print axioms VPSP.P2NSRSSingleActualZeroSliceRectangle.canonicalOwnedPhysicalBase_singleActualZeroSliceRectangle_iUnion
#print axioms VPSP.P2NSRSSingleActualZeroSliceRectangle.exists_singleActualZeroSliceRectangle_physicalBase_area
