import Research.NoiseSelectedRectification.N2WithinCellAffineGap20260926
import Research.NoiseSelectedRectification.P2NSRSEuclideanProductCoordinate

/-!
# Euclidean inverse agreement on a selected cell

The strict Euclidean inverse agrees with the owned topological inverse on a
neighborhood of the base coordinate.  To apply this to an entire canonical
allocated cell, its coordinate image must be contained in that neighborhood.
The canonical grid certificate by itself only bounds the physical source ball.
-/

namespace VPSP.N2SelectedCellEuclideanInverseAgreement20260926

open Set Filter Metric
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.N2SelectedCellGapGeometry20260926
open VPSP.N2WithinCellAffineGap20260926

noncomputable section

/-- A radius on which the two inverses agree exists at every canonical base.
This is a germ radius; no containment of the selected cell is asserted. -/
theorem exists_selectedCell_euclideanInverse_agreement_radius
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    let x : NSRSAmbient d :=
      nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let q0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    ∃ r : ℝ, 0 < r ∧
      ∀ q ∈ ball q0 r,
        euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x q =
          (euclideanRankSelectedProductChart data.forward hf x).symm q := by
  dsimp only
  let x : NSRSAmbient d :=
    nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let q0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  have h := eventuallyEq_euclideanLocalInverse_euclideanChart_symm
    data.forward hf x
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp h
  exact ⟨r, hr, fun q hq => hball hq⟩

/-- The exact missing containment premise promotes germ agreement to every
coordinate of the actual disjointified cell. -/
theorem selectedCell_euclideanInverse_eq_physicalInverse_of_image_subset_ball
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) (r : ℝ)
    (hball :
      let x : NSRSAmbient d :=
        nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
      let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
      let e := nearLevelCanonicalAllocationTargetToAmbient data hclean howner hnonescape hne n
      ∀ w ∈ selectedCellChartImage data hclean howner hnonescape hne n,
        WithLp.toLp 2 (e.symm w) ∈
          ball (euclideanRankSelectedProductCoordinate data.forward hf x x) r)
    (hagree :
      let x : NSRSAmbient d :=
        nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
      let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
      ∀ q ∈ ball (euclideanRankSelectedProductCoordinate data.forward hf x x) r,
        euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x q =
          (euclideanRankSelectedProductChart data.forward hf x).symm q) :
    let x : NSRSAmbient d :=
      nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let e := nearLevelCanonicalAllocationTargetToAmbient data hclean howner hnonescape hne n
    ∀ w ∈ selectedCellChartImage data hclean howner hnonescape hne n,
      euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
          (WithLp.toLp 2 (e.symm w)) =
        selectedCellPhysicalInverse data hclean howner hnonescape hne n w := by
  dsimp only at hball hagree ⊢
  intro w hw
  rw [hagree _ (hball w hw)]
  rfl

/-- Under the same explicit coordinate-window containment, the Euclidean
inverse of the whole coordinate image is exactly the physical allocated cell. -/
theorem selectedCell_euclideanInverse_image_eq_cell_of_image_subset_ball
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) (r : ℝ)
    (hball :
      let x : NSRSAmbient d :=
        nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
      let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
      let e := nearLevelCanonicalAllocationTargetToAmbient data hclean howner hnonescape hne n
      ∀ w ∈ selectedCellChartImage data hclean howner hnonescape hne n,
        WithLp.toLp 2 (e.symm w) ∈
          ball (euclideanRankSelectedProductCoordinate data.forward hf x x) r)
    (hagree :
      let x : NSRSAmbient d :=
        nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
      let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
      ∀ q ∈ ball (euclideanRankSelectedProductCoordinate data.forward hf x x) r,
        euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x q =
          (euclideanRankSelectedProductChart data.forward hf x).symm q) :
    let x : NSRSAmbient d :=
      nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let e := nearLevelCanonicalAllocationTargetToAmbient data hclean howner hnonescape hne n
    (fun w => euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
      (WithLp.toLp 2 (e.symm w))) ''
      selectedCellChartImage data hclean howner hnonescape hne n =
      nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n := by
  dsimp only at hball hagree ⊢
  calc
    (fun w => euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num))
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n)
        (WithLp.toLp 2
          ((nearLevelCanonicalAllocationTargetToAmbient data hclean howner hnonescape hne n).symm w))) ''
        selectedCellChartImage data hclean howner hnonescape hne n =
      selectedCellPhysicalInverse data hclean howner hnonescape hne n ''
        selectedCellChartImage data hclean howner hnonescape hne n := by
          apply Set.image_congr
          exact selectedCell_euclideanInverse_eq_physicalInverse_of_image_subset_ball
            data hclean howner hnonescape hne n r hball hagree
    _ = nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n :=
      selectedCellPhysicalInverse_image_eq_cell data hclean howner hnonescape hne n

end

end VPSP.N2SelectedCellEuclideanInverseAgreement20260926

#print axioms VPSP.N2SelectedCellEuclideanInverseAgreement20260926.exists_selectedCell_euclideanInverse_agreement_radius
#print axioms VPSP.N2SelectedCellEuclideanInverseAgreement20260926.selectedCell_euclideanInverse_eq_physicalInverse_of_image_subset_ball
#print axioms VPSP.N2SelectedCellEuclideanInverseAgreement20260926.selectedCell_euclideanInverse_image_eq_cell_of_image_subset_ball
