import Research.NoiseSelectedRectification.P2NSRSCanonicalNormalTangentSections
import Research.NoiseSelectedRectification.P2NSRSEuclideanProductCoordinate

/-!
# Exact identification of canonical and Euclidean coordinate representatives

The canonical COV representative uses the raw range/kernel product, while the
strict inverse COV uses the same product with `WithLp 2`.  They represent the
same physical subcell exactly; the only change is `WithLp.toLp`.  This is a
set-level coordinate identification, not a measure transport theorem.
-/

namespace VPSP.G2_2CanonicalEuclideanCoordinateIdentification20260921

open Set
open VPSP.P1CleanStratumLocalGeometry VPSP.P1RankSelectedProductCoV
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSLocalCOVCell VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSEuclideanProductCoordinate

noncomputable section

/-- The canonical coordinate subcell is exactly the raw rank-selected chart
image of the physical subcell. -/
theorem canonicalOwnedCoordinateSubcell_eq_rankSelectedChart_image
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d) (cell : Set (NSRSAmbient d)) :
    canonicalOwnedCoordinateSubcell data hclean x cell =
      rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x '' cell := by
  ext p
  constructor
  · rintro ⟨z, hz, hcoord⟩
    refine ⟨z, hz, ?_⟩
    have h := congrArg (canonicalTargetToAmbient data hclean x).symm hcoord
    simpa [localCOVCellChart, ambientizedRankSelectedProductChart] using h
  · rintro ⟨z, hz, hraw⟩
    refine ⟨z, hz, ?_⟩
    change localCOVCellChart data hclean x
      (canonicalTargetToAmbient data hclean x) z =
        canonicalTargetToAmbient data hclean x p
    rw [localCOVCellChart]
    simpa [ambientizedRankSelectedProductChart] using
      congrArg (canonicalTargetToAmbient data hclean x) hraw

/-- Euclidean inverse coordinates of a physical subcell are the `WithLp`
transport of its canonical raw coordinate subcell. -/
theorem euclideanRankSelectedChart_image_eq_toLp_canonicalOwnedCoordinateSubcell
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d) (cell : Set (NSRSAmbient d)) :
    euclideanRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x '' cell =
      WithLp.toLp 2 '' canonicalOwnedCoordinateSubcell data hclean x cell := by
  rw [canonicalOwnedCoordinateSubcell_eq_rankSelectedChart_image data hclean x cell]
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨rankSelectedOrthogonalProductChart data.forward
      (hclean.1.of_le (by norm_num)) x z, ⟨z, hz, rfl⟩,
      euclideanRankSelectedProductChart_apply data.forward
        (hclean.1.of_le (by norm_num)) x z⟩
  · rintro ⟨p, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, (euclideanRankSelectedProductChart_apply data.forward
      (hclean.1.of_le (by norm_num)) x z).symm⟩


/-- On an explicit inverse-agreement window, the strict nonlinear inverse
maps the `WithLp` transport of the canonical coordinate representative back
onto the original physical cell.  Source membership and agreement are both
necessary: the coordinate set equality alone does not make a strict local
inverse equal to the chart inverse. -/
theorem euclideanLocalInverse_image_toLp_canonicalOwnedCoordinateSubcell_eq_cell
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d) (cell : Set (NSRSAmbient d))
    (hsource : cell ⊆
      (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).source)
    (hagree : ∀ q ∈ euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x '' cell,
      euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x q =
      (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).symm q) :
    euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x ''
        (WithLp.toLp 2 '' canonicalOwnedCoordinateSubcell data hclean x cell) = cell := by
  rw [← euclideanRankSelectedChart_image_eq_toLp_canonicalOwnedCoordinateSubcell
    data hclean x cell]
  apply Subset.antisymm
  · rintro y ⟨q, ⟨z, hz, rfl⟩, rfl⟩
    rw [hagree _ ⟨z, hz, rfl⟩,
      (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).left_inv (hsource hz)]
    exact hz
  · intro z hz
    refine ⟨euclideanRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x z, ⟨z, hz, rfl⟩, ?_⟩
    rw [hagree _ ⟨z, hz, rfl⟩]
    exact (euclideanRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x).left_inv (hsource hz)

end
end VPSP.G2_2CanonicalEuclideanCoordinateIdentification20260921

#print axioms VPSP.G2_2CanonicalEuclideanCoordinateIdentification20260921.canonicalOwnedCoordinateSubcell_eq_rankSelectedChart_image
#print axioms VPSP.G2_2CanonicalEuclideanCoordinateIdentification20260921.euclideanRankSelectedChart_image_eq_toLp_canonicalOwnedCoordinateSubcell
#print axioms VPSP.G2_2CanonicalEuclideanCoordinateIdentification20260921.euclideanLocalInverse_image_toLp_canonicalOwnedCoordinateSubcell_eq_cell
