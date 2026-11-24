import Research.NoiseSelectedRectification.N2NearLevelCanonicalSubcellCOVAssembly20260926
import Research.NoiseSelectedRectification.N1AffineHorizontalGaussianTransport20260924

/-!
# Geometry of the selected N2 cell gap

Each selected cell lies in one finite canonical ball. Its actual local square
chart is continuous, so its image is bounded. An unbounded exact zero fibre
therefore always leaves a zero-residual point outside that image. This applies
to the literal affine-sheet NSR-S skeleton and rules out a fixed positive
residual gap on the complement of one selected chart image.
-/

namespace VPSP.N2SelectedCellGapGeometry20260926

open Set
open VPSP.P1RankSelectedProductChartRegularity
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalCellCover
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N1AffineHorizontalGaussianTransport20260924

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- The actual selected chart image, with its existing allocation base and
canonical ambientization. -/
def selectedCellChartImage
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) : Set (NSRSAmbient d) :=
  localCOVCellChart data hclean
    (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)
    (nearLevelCanonicalAllocationTargetToAmbient data hclean howner hnonescape hne n) ''
    nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n

/-- A cell image remains bounded even when the full zero fibre is not. -/
theorem isBounded_selectedCellChartImage
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    Bornology.IsBounded (selectedCellChartImage data hclean howner hnonescape hne n) := by
  let x : NSRSAmbient d :=
    nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let r : ℝ := 1 / ((reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner
    (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n)
    (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n) : ℝ) + 1)
  let chart := localCOVCellChart data hclean x
    (nearLevelCanonicalAllocationTargetToAmbient data hclean howner hnonescape hne n)
  have hsource : nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ⊆
      Metric.ball x r := by
    simpa only [x, r, canonicalSourceOfIndex,
      reciprocalGridCanonicalOwnedCOVCellSource, localCOVCellSource,
      nearLevelCanonicalAllocationIndex, nearLevelCanonicalAllocationLabel,
      nearLevelCanonicalAllocationBase] using
      (nearLevelCanonicalAllocatedCell_subset_canonicalSourceOfIndex
        data hclean howner hnonescape hne n)
  have hcont : Continuous chart := by
    exact (contDiff_ambientizedRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x
      (nearLevelCanonicalAllocationTargetToAmbient data hclean howner hnonescape hne n)).continuous
  have hbounded : Bornology.IsBounded (chart '' Metric.closedBall x r) :=
    ((isCompact_closedBall x r).image hcont).isBounded
  exact hbounded.subset (by
    simpa only [selectedCellChartImage, chart, x] using
      (Set.image_mono (hsource.trans Metric.ball_subset_closedBall)))

/-- Unboundedness of the actual F-side zero fibre forces a zero-residual point
in every selected cell gap. -/
theorem exists_zeroFibre_outside_selectedCellChartImage
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (hunbounded : ¬ Bornology.IsBounded data.zeroFibre) (n : ℕ) :
    ∃ z ∈ data.zeroFibre,
      z ∉ selectedCellChartImage data hclean howner hnonescape hne n := by
  by_contra h
  apply hunbounded
  exact (isBounded_selectedCellChartImage data hclean howner hnonescape hne n).subset
    (by
      intro z hz
      by_contra hnot
      exact h ⟨z, hz, hnot⟩)

/-- The Euclidean affine sheet is unbounded, as witnessed by its literal
isometric horizontal parametrization. -/
theorem affineSheet_zeroFibre_unbounded :
    ¬ Bornology.IsBounded affineSheetNSRSSkeleton.zeroFibre := by
  intro hbounded
  rw [← range_affineSheetHorizontalParam_eq_zeroFibre] at hbounded
  obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp hbounded
  have hdist := hC 0 (C + 1)
  have hnonneg : 0 ≤ C := by
    have := hC 0 0
    simpa using this
  have hvalue : dist (affineSheetHorizontalParam 0)
      (affineSheetHorizontalParam (C + 1)) = C + 1 := by
    rw [affineSheetHorizontalParam_isometry.dist_eq, Real.dist_eq]
    rw [show 0 - (C + 1) = -(C + 1) by ring, abs_neg,
      abs_of_nonneg (by linarith)]
  linarith

/-- In the actual affine F-side skeleton, the complement of each selected
chart image contains a point of exactly zero residual. This makes no claim
about the smaller cell-minus-image set. -/
theorem affineSheet_selectedCell_gap_contains_zero
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    ∃ z : NSRSAmbient 2,
      z ∉ selectedCellChartImage affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n ∧
      affineSheetNSRSSkeleton.residual z = 0 := by
  obtain ⟨z, hz, hout⟩ := exists_zeroFibre_outside_selectedCellChartImage
    affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
    affineSheet_zeroFibre_unbounded n
  exact ⟨z, hout, hz⟩

/-- No positive pointwise residual barrier can hold on the complement of a
single selected affine chart image. -/
theorem affineSheet_no_positive_selectedCell_gap
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    ¬ ∃ delta : ℝ, 0 < delta ∧ ∀ z : NSRSAmbient 2,
      z ∉ selectedCellChartImage affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n →
      delta ≤ ‖affineSheetNSRSSkeleton.residual z‖ := by
  rintro ⟨delta, hdelta, hgap⟩
  obtain ⟨z, hout, hzero⟩ :=
    affineSheet_selectedCell_gap_contains_zero hnonescape hne n
  have := hgap z hout
  rw [hzero, norm_zero] at this
  linarith

/-- The proposed containment of a cell's image omission in the complement
of the whole promoted region would force exact self-coverage. This is a
set-theoretic constraint, independent of residual estimates. -/
theorem cell_subset_selectedCellChartImage_of_omission_outside_region
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    (homission : nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n \
      selectedCellChartImage data hclean howner hnonescape hne n ⊆
        (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ) :
    nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ⊆
      selectedCellChartImage data hclean howner hnonescape hne n := by
  intro z hz
  by_contra hnot
  have houtside := homission ⟨hz, hnot⟩
  apply houtside
  exact Set.mem_iUnion.2 ⟨n, hz⟩

end
end VPSP.N2SelectedCellGapGeometry20260926

#print axioms VPSP.N2SelectedCellGapGeometry20260926.affineSheet_no_positive_selectedCell_gap
#print axioms VPSP.N2SelectedCellGapGeometry20260926.cell_subset_selectedCellChartImage_of_omission_outside_region
