import Research.NoiseSelectedRectification.G2_2AffineSelectedSourceLocalBall20260924
import Research.NoiseSelectedRectification.G2_2AffineSheetCanonicalCOVCell20260923

/-!
# Fixed-local selected-source COV cells for the affine sheet

At one specified affine-sheet centre, any requested positive *upper bound* on
the radius can be met by shrinking the already local canonical COV cell and
the actual strict-IFT selected-source ball together.  This is a fixed-centre
statement: it neither compares sources at different centres nor supplies a
uniform grid, nonescape, tail, coarea, or posterior conclusion.
-/

namespace VPSP.G2_2AffineSelectedSourceFixedLocalCOV20260924

open Set Metric
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSelectedSourceLocalBall20260924
open VPSP.G2_2AffineSheetCanonicalCOVCell20260923
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSLocalCOVCell VPSP.P2NSRSCanonicalCellCover

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- A canonical local COV certificate remains valid after reducing its
radius, provided the new radius is positive. -/
theorem IsCanonicalOwnedCOVCell.restrict_radius
    {r c r' : ℝ} (hcell : IsCanonicalOwnedCOVCell affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility () q r c)
    (hr' : 0 < r') (hr'le : r' ≤ r) :
    IsCanonicalOwnedCOVCell affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility () q r' c := by
  rcases hcell with ⟨hr, hc, hsource, hmeas, hinj, hchart_meas, hderiv,
    hdet_lower, hdet_near, hstratum, hzero⟩
  refine ⟨hr', hc, ?_, localCOVCellSource_measurable _ _, ?_, hchart_meas,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact hsource (Metric.ball_subset_ball hr'le hz)
  · exact hinj.mono (Metric.ball_subset_ball hr'le)
  · intro z hz
    exact (hderiv z (Metric.ball_subset_ball hr'le hz)).mono
      (Metric.ball_subset_ball hr'le)
  · intro z hz
    exact hdet_lower z (Metric.ball_subset_ball hr'le hz)
  · intro z hz
    exact hdet_near z (Metric.ball_subset_ball hr'le hz)
  · intro z hz
    exact hstratum z (Metric.ball_subset_ball hr'le hz)
  · intro z hz
    exact hzero z (Metric.ball_subset_ball hr'le hz)

/-- For a specified affine-sheet centre and positive radius cap, there is a
positive canonical local COV cell whose source lies in the actual selected
strict-IFT source and whose radius does not exceed that cap. -/
theorem exists_affineSheet_selectedSource_fixedLocalCOVCell
    (q : affineSheetPlaneStratum ()) (R : ℝ) (hR : 0 < R) :
    ∃ r c : ℝ, 0 < r ∧ r ≤ R ∧
      IsCanonicalOwnedCOVCell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility () q r c ∧
      Metric.ball (q : Plane) r ⊆
        (rankSelectedOrthogonalProductChart affineSheetPlaneForward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (q : Plane)).source := by
  rcases exists_affineSheet_selectedSource_ball q with ⟨rs, hrs, hs_source⟩
  rcases exists_affineSheet_canonicalOwnedCOVCell q with ⟨rc, c, hcell⟩
  let r := min R (min rs rc)
  have hr : 0 < r := lt_min hR (lt_min hrs hcell.1)
  have hrR : r ≤ R := min_le_left _ _
  have hrrc : r ≤ rc := le_trans (min_le_right _ _) (min_le_right _ _)
  have hrrs : r ≤ rs := le_trans (min_le_right _ _) (min_le_left _ _)
  refine ⟨r, c, hr, hrR,
    VPSP.G2_2AffineSelectedSourceFixedLocalCOV20260924.IsCanonicalOwnedCOVCell.restrict_radius
      hcell hr hrrc, ?_⟩
  intro z hz
  exact hs_source (Metric.ball_subset_ball hrrs hz)

end
end VPSP.G2_2AffineSelectedSourceFixedLocalCOV20260924

#print axioms VPSP.G2_2AffineSelectedSourceFixedLocalCOV20260924.IsCanonicalOwnedCOVCell.restrict_radius
#print axioms VPSP.G2_2AffineSelectedSourceFixedLocalCOV20260924.exists_affineSheet_selectedSource_fixedLocalCOVCell
