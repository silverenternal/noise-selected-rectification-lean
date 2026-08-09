import Research.NoiseSelectedRectification.P2NSRSCanonicalCellCover
import Research.NoiseSelectedRectification.P2NSRSNormalGramBase

/-!
# Arbitrary local Jacobian distortion on canonical NSR-S cells

The canonical-cell cover was selected with a convenient unit determinant
oscillation.  For a nonlinear small-noise argument that is not enough: the
error window must be allowed to shrink independently at every literal
stratum point.  This file derives such windows from the actual residual
chart, and turns their determinant oscillation into a reciprocal-Jacobian
bound.

This remains an *ambient square-chart* statement.  It is deliberately not
called a Hausdorff or coarea identity.  The later N1 bridge must still show
that the zero-normal slice carries the intrinsic `dH / normalGram` density.
-/

namespace VPSP.P2NSRSCanonicalCellDistortion

open Set
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P2NSRSCanonicalCellCover

noncomputable section

/-- A canonical local cell with an explicitly chosen determinant tolerance.
The underlying source, chart, and owner are still obtained from the actual
residual; this predicate adds no atlas or analytic data. -/
def HasCanonicalCellDetDistortion
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (alpha : ι) (x : data.stratum alpha) (r c delta : ℝ) : Prop :=
  0 < r ∧ 0 < c ∧
    localCOVCellSource (x : NSRSAmbient d) r ⊆
      (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)).source ∧
    MeasurableSet (localCOVCellSource (x : NSRSAmbient d) r) ∧
    Set.InjOn (localCOVCellChart data hclean (x : NSRSAmbient d)
      (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)))
      (localCOVCellSource (x : NSRSAmbient d) r) ∧
    Measurable (localCOVCellChart data hclean (x : NSRSAmbient d)
      (canonicalTargetToAmbient data hclean (x : NSRSAmbient d))) ∧
    (∀ z ∈ localCOVCellSource (x : NSRSAmbient d) r,
      HasFDerivWithinAt
        (localCOVCellChart data hclean (x : NSRSAmbient d)
          (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)))
        (localCOVCellDerivative data hclean (x : NSRSAmbient d)
          (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)) z)
        (localCOVCellSource (x : NSRSAmbient d) r) z) ∧
    (∀ z ∈ localCOVCellSource (x : NSRSAmbient d) r,
      c ≤ |(localCOVCellDerivative data hclean (x : NSRSAmbient d)
        (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)) z).det|) ∧
    (∀ z ∈ localCOVCellSource (x : NSRSAmbient d) r,
      |(localCOVCellDerivative data hclean (x : NSRSAmbient d)
        (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)) z).det - 1| < delta) ∧
    (∀ z ∈ localCOVCellSource (x : NSRSAmbient d) r,
      data.forward z = data.target ↔ z ∈ data.stratum alpha)

/-- The C² local chart theorem supplies a canonical physical cell at every
positive determinant tolerance.  The base determinant is first identified
as one, so the tolerance is an actual nonlinear distortion of the chosen
square COV chart rather than a detached numerical parameter. -/
theorem exists_canonicalCellDetDistortion
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (x : data.stratum alpha) {delta : ℝ} (hdelta : 0 < delta) :
    ∃ r c : ℝ, HasCanonicalCellDetDistortion data hclean alpha x r c delta := by
  rcases exists_canonical_quantitative_owned_localCOVCell data hclean howner alpha x.property
    (show 0 < delta from hdelta) with
    ⟨r, c, hr, hc, hsource, hmeas, hinj, hchartmeas, hderiv, hlower, hosc, hslice, htarget⟩
  refine ⟨r, c, hr, hc, hsource, hmeas, hinj, hchartmeas, hderiv, hlower, ?_, htarget⟩
  intro z hz
  have hbase :
      (localCOVCellDerivative data hclean (x : NSRSAmbient d)
        (canonicalTargetToAmbient data hclean (x : NSRSAmbient d))
        (x : NSRSAmbient d)).det = 1 := by
    rw [fderiv_canonical_localCOVCellChart_base]
    change (LinearMap.id : NSRSAmbient d →ₗ[ℝ] NSRSAmbient d).det = 1
    rw [LinearMap.det_id]
  simpa [hbase] using hosc z hz

/-- On a cell with tolerance strictly below one, the actual determinant is
strictly positive and lies in the expected multiplicative window. -/
theorem determinant_bounds_of_canonicalCellDetDistortion
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (alpha : ι) (x : data.stratum alpha) {r c delta : ℝ}
    (hcell : HasCanonicalCellDetDistortion data hclean alpha x r c delta)
    (hdelta : delta < 1) {z : NSRSAmbient d}
    (hz : z ∈ localCOVCellSource (x : NSRSAmbient d) r) :
    1 - delta < |(localCOVCellDerivative data hclean (x : NSRSAmbient d)
      (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)) z).det| ∧
      |(localCOVCellDerivative data hclean (x : NSRSAmbient d)
        (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)) z).det| < 1 + delta := by
  have hosc := hcell.2.2.2.2.2.2.2.2.1 z hz
  let D : ℝ := (localCOVCellDerivative data hclean (x : NSRSAmbient d)
    (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)) z).det
  have hosc' := abs_sub_lt_iff.mp hosc
  have hlow : 1 - delta < D := by
    dsimp only [D]
    linarith [hosc'.2]
  have hupp : D < 1 + delta := by
    dsimp only [D]
    linarith [hosc'.1]
  have hDpos : 0 < D := by linarith
  simpa only [D, abs_of_pos hDpos] using ⟨hlow, hupp⟩

/-- The previous additive window yields the reciprocal-Jacobian interval
needed in a dominated local COV estimate.  This is the strongest inverse
determinant statement justified before the Hausdorff/coarea bridge. -/
theorem reciprocal_determinant_bounds_of_canonicalCellDetDistortion
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (alpha : ι) (x : data.stratum alpha) {r c delta : ℝ}
    (hcell : HasCanonicalCellDetDistortion data hclean alpha x r c delta)
    (_hdelta_pos : 0 < delta) (hdelta : delta < 1) {z : NSRSAmbient d}
    (hz : z ∈ localCOVCellSource (x : NSRSAmbient d) r) :
    (1 + delta)⁻¹ < |(localCOVCellDerivative data hclean (x : NSRSAmbient d)
      (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)) z).det|⁻¹ ∧
      |(localCOVCellDerivative data hclean (x : NSRSAmbient d)
        (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)) z).det|⁻¹ < (1 - delta)⁻¹ := by
  rcases determinant_bounds_of_canonicalCellDetDistortion data hclean alpha x hcell hdelta hz with
    ⟨hlow, hupp⟩
  have hlow_pos : 0 < 1 - delta := by linarith
  have hdet_pos : 0 < |(localCOVCellDerivative data hclean (x : NSRSAmbient d)
      (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)) z).det| :=
    lt_trans hlow_pos hlow
  constructor
  · simpa only [one_div] using one_div_lt_one_div_of_lt hdet_pos hupp
  · simpa only [one_div] using one_div_lt_one_div_of_lt hlow_pos hlow

/-- The reciprocal ambient Jacobian has a quantitative relative-error bound
on every sufficiently sharp canonical cell.  This is the form consumed by a
future dominated-convergence comparison: the nonlinear COV density differs
from its base value one by at most `delta / (1 - delta)`.  It remains an
ambient square-chart bound and therefore does not assert the missing
Hausdorff/coarea identity. -/
theorem abs_reciprocal_determinant_sub_one_lt_of_canonicalCellDetDistortion
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (alpha : ι) (x : data.stratum alpha) {r c delta : ℝ}
    (hcell : HasCanonicalCellDetDistortion data hclean alpha x r c delta)
    (hdelta_pos : 0 < delta) (hdelta : delta < 1) {z : NSRSAmbient d}
    (hz : z ∈ localCOVCellSource (x : NSRSAmbient d) r) :
    abs ((abs ((localCOVCellDerivative data hclean (x : NSRSAmbient d)
      (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)) z).det))⁻¹ - 1) <
      delta / (1 - delta) := by
  rcases reciprocal_determinant_bounds_of_canonicalCellDetDistortion
    data hclean alpha x hcell hdelta_pos hdelta hz with ⟨hlow, hupp⟩
  have hden_pos : 0 < 1 - delta := by linarith
  have hsum_pos : 0 < 1 + delta := by linarith
  have hleft_aux : 1 - delta / (1 - delta) ≤ (1 + delta)⁻¹ := by
    rw [inv_eq_one_div]
    field_simp [hden_pos.ne', hsum_pos.ne']
    nlinarith [sq_nonneg delta]
  have hleft : -(delta / (1 - delta)) <
      (abs ((localCOVCellDerivative data hclean (x : NSRSAmbient d)
        (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)) z).det))⁻¹ - 1 := by
    have : 1 - delta / (1 - delta) <
        (abs ((localCOVCellDerivative data hclean (x : NSRSAmbient d)
          (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)) z).det))⁻¹ :=
      lt_of_le_of_lt hleft_aux hlow
    linarith
  have hupp' :
      (abs ((localCOVCellDerivative data hclean (x : NSRSAmbient d)
        (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)) z).det))⁻¹ <
        1 + delta / (1 - delta) := by
    calc
      (abs ((localCOVCellDerivative data hclean (x : NSRSAmbient d)
        (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)) z).det))⁻¹ <
          (1 - delta)⁻¹ := hupp
      _ = 1 + delta / (1 - delta) := by
        field_simp [hden_pos.ne']
        ring
  exact abs_lt.mpr ⟨hleft, by linarith⟩

end

end VPSP.P2NSRSCanonicalCellDistortion

#print axioms VPSP.P2NSRSCanonicalCellDistortion.exists_canonicalCellDetDistortion
#print axioms VPSP.P2NSRSCanonicalCellDistortion.determinant_bounds_of_canonicalCellDetDistortion
#print axioms VPSP.P2NSRSCanonicalCellDistortion.reciprocal_determinant_bounds_of_canonicalCellDetDistortion
#print axioms VPSP.P2NSRSCanonicalCellDistortion.abs_reciprocal_determinant_sub_one_lt_of_canonicalCellDetDistortion
