import Research.NoiseSelectedRectification.P2NSRSCanonicalGridCOV
import Research.NoiseSelectedRectification.N1FixedPivotReplacementChartContinuity20260925

/-!
# Nesting the canonical source inside the replacement-selected source

The least reciprocal-grid replacement certificate on a fixed stratum/pivot
piece is no larger than the canonical reciprocal-grid index.  Since the
replacement radius is reciprocal in that index, each existing canonical
source ball (and hence every cell already contained in it) lies inside the
replacement-selected source ball.  This propagates the explicit replacement
certificate through existing physical cells without identifying its source
with the independently selected IFT source.
-/

namespace VPSP.N1CanonicalReplacementSelectorNesting20261007

open Set
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSCanonicalCellCover
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P2NSRSStratumOwnership
open VPSP.N1MovingCentreQuantitativeReplacementChart20260925
open VPSP.N1FixedPivotReplacementSelectorBorel20260925
open VPSP.N1FixedPivotCanonicalDeterminantContinuity20260925

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- A canonical COV certificate gives the explicit replacement certificate at
the same centre, radius, and Jacobian lower bound.  The old IFT-source
inclusion is intentionally discarded; determinant oscillation is converted
using the identity derivative at the canonical chart's centre. -/
theorem quantitativeReplacementOwnedCOVCell_of_canonicalOwnedCOVCell
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (alpha : ι) (x : data.stratum alpha) (r c : ℝ)
    (hcertificate : IsCanonicalOwnedCOVCell data hclean alpha x r c) :
    IsQuantitativeReplacementOwnedCOVCell data hclean alpha x r c := by
  rcases hcertificate with
    ⟨hr, hc, _hselectedSource, hmeas, hinj, hchart, hderiv, hdet,
      hoscillation, hslice, hownership⟩
  have hbase := fderiv_canonical_localCOVCellChart_base data hclean
    (x : NSRSAmbient d)
  have hbaseDet :
      (localCOVCellDerivative data hclean (x : NSRSAmbient d)
        (canonicalTargetToAmbient data hclean (x : NSRSAmbient d))
        (x : NSRSAmbient d)).det = 1 := by
    rw [hbase]
    exact LinearMap.det_id
  refine ⟨hr, hc, hmeas, hinj, hchart, hderiv, hdet, ?_, hslice, hownership⟩
  intro z hz
  simpa only [hbaseDet] using hoscillation z hz

/-- The replacement selector's least-index certificate, exposed for direct
use by downstream source and COV consumers. -/
theorem fixedPivotReplacementCertificateIndex_spec
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (I : Finset (Fin m))
    (x : StratumPivotPiece data alpha I) :
    IsReciprocalGridQuantitativeReplacementOwnedCOVCell data hclean alpha
      x.toStratum
      (fixedPivotReplacementCertificateIndex data hclean howner alpha I x) := by
  classical
  unfold fixedPivotReplacementCertificateIndex
  exact Nat.find_spec (exists_reciprocalGridQuantitativeReplacementOwnedCOVCell
    data hclean howner alpha x.toStratum)

/-- Any canonical grid certificate on a fixed pivot piece bounds the least
replacement-selector index. -/
theorem fixedPivotReplacementCertificateIndex_le_of_canonicalGridCertificate
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (I : Finset (Fin m))
    (x : StratumPivotPiece data alpha I) (n : ℕ)
    (hcanonical : IsReciprocalGridCanonicalOwnedCOVCell data hclean alpha
      x.toStratum n) :
    fixedPivotReplacementCertificateIndex data hclean howner alpha I x ≤ n := by
  have hreplacement :=
    quantitativeReplacementOwnedCOVCell_of_canonicalOwnedCOVCell
      data hclean alpha x.toStratum _ _ hcanonical
  classical
  change Nat.find (exists_reciprocalGridQuantitativeReplacementOwnedCOVCell
    data hclean howner alpha x.toStratum) ≤ n
  exact Nat.find_min'
    (exists_reciprocalGridQuantitativeReplacementOwnedCOVCell
      data hclean howner alpha x.toStratum)
    hreplacement

/-- The source selected by the canonical least grid index is contained in the
source selected by the least fixed-pivot replacement certificate. -/
theorem canonicalSource_subset_fixedPivotReplacementSource
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (I : Finset (Fin m))
    (x : StratumPivotPiece data alpha I) :
    reciprocalGridCanonicalOwnedCOVCellSource data hclean howner alpha
      x.toStratum ⊆
    localCOVCellSource (x : NSRSAmbient d)
      (1 / ((fixedPivotReplacementCertificateIndex data hclean howner alpha I x : ℝ) + 1)) := by
  have hindex := fixedPivotReplacementCertificateIndex_le_of_canonicalGridCertificate
    data hclean howner alpha I x
    (reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner alpha x.toStratum)
    (reciprocalGridCanonicalOwnedCOVCellIndex_spec data hclean howner alpha x.toStratum)
  have hden :
      (fixedPivotReplacementCertificateIndex data hclean howner alpha I x : ℝ) + 1 ≤
        (reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner alpha
          x.toStratum : ℝ) + 1 := by
    exact_mod_cast Nat.succ_le_succ hindex
  have hradius :
      1 / ((reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner alpha
          x.toStratum : ℝ) + 1) ≤
        1 / ((fixedPivotReplacementCertificateIndex data hclean howner alpha I x : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) hden
  unfold reciprocalGridCanonicalOwnedCOVCellSource localCOVCellSource
  exact Metric.ball_subset_ball hradius

/-- Existing measurable allocation subcells inherit the replacement-selected
source bound by transitivity; their physical sets are not changed. -/
theorem cell_subset_fixedPivotReplacementSource_of_canonicalSource
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (I : Finset (Fin m))
    (x : StratumPivotPiece data alpha I)
    {cell : Set (NSRSAmbient d)}
    (hcell : cell ⊆ reciprocalGridCanonicalOwnedCOVCellSource data hclean howner alpha
      x.toStratum) :
    cell ⊆ localCOVCellSource (x : NSRSAmbient d)
      (1 / ((fixedPivotReplacementCertificateIndex data hclean howner alpha I x : ℝ) + 1)) :=
  hcell.trans (canonicalSource_subset_fixedPivotReplacementSource
    data hclean howner alpha I x)

end
end VPSP.N1CanonicalReplacementSelectorNesting20261007

#print axioms VPSP.N1CanonicalReplacementSelectorNesting20261007.quantitativeReplacementOwnedCOVCell_of_canonicalOwnedCOVCell
#print axioms VPSP.N1CanonicalReplacementSelectorNesting20261007.fixedPivotReplacementCertificateIndex_spec
#print axioms VPSP.N1CanonicalReplacementSelectorNesting20261007.fixedPivotReplacementCertificateIndex_le_of_canonicalGridCertificate
#print axioms VPSP.N1CanonicalReplacementSelectorNesting20261007.canonicalSource_subset_fixedPivotReplacementSource
#print axioms VPSP.N1CanonicalReplacementSelectorNesting20261007.cell_subset_fixedPivotReplacementSource_of_canonicalSource
