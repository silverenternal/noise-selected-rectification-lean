import Research.NoiseSelectedRectification.P2ActualWeightedSliceArea
import Research.NoiseSelectedRectification.P2NSRSIntrinsicGqBudgetMass
import Research.NoiseSelectedRectification.G2_2LocalIntrinsicGqDensityFloor20260923

/-!
# Generic actual zero-slice charge by the promoted intrinsic `G_q`

The live tangent Jacobian should not be bounded pointwise by `G_q`.  The
actual weighted area formula transports that Jacobian exactly to Hausdorff
measure.  This module combines that transport with the principal-term floor
inside the promoted `G_q`, obtaining a literal same-cell charge with no
auxiliary envelope.
-/

namespace VPSP.N1GenericActualZeroSliceGqCharge20260925

open MeasureTheory Set Metric
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2ActualFullRectangleDCT VPSP.P2ActualInverseTangentJacobian
open VPSP.P2ActualTangentSliceArea VPSP.P2ActualWeightedSliceArea
open VPSP.P2NSRSClosedGridTaylor VPSP.P2NSRSPivotNormalScale
open VPSP.P2NSRSIntrinsicGqBudget
open VPSP.G2_2LocalIntrinsicGqDensityFloor20260923

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- The exact zero-slice coefficient left after the live normal Gaussian
cancellation, expressed on tangent coordinates. -/
def actualZeroSlicePrincipalChargeIntegrand
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (t : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) : ℝ≥0∞ :=
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let z := actualZeroSlice data hclean x t
  ENNReal.ofReal (normalGramFactor (actualTangentMap data hclean x (p0.fst, t))) *
    ENNReal.ofReal (data.gaussianWeight z / data.normalGram z)

/-- On one actual owned zero-slice cell, the complete tangent-Jacobian times
Gaussian-over-forward-Gram charge is bounded by the literal promoted `G_q`
mass of its owner stratum.  The tangent Jacobian disappears through the
weighted area formula; it is not estimated by an extra chart constant.

The dimension equality is kept explicit because `stratumDim` is an argument
of the global budget rather than a field of `NSRSFibreSkeleton`. -/
theorem exists_owned_actualZeroSlice_principalCharge_le_gqStratumMass
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (stratumDim : ι → ℕ) (alpha : ι)
    {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (hdim : stratumDim alpha = Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) :
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    ∃ r > 0, ∀ cell ⊆ closedBall p0.snd r, MeasurableSet cell →
      (∫⁻ t in cell, actualZeroSlicePrincipalChargeIntegrand data hclean x t
        ∂Measure.euclideanHausdorffMeasure (stratumDim alpha)) ≤
      closedGridIntrinsicGqStratumMass q data hclean.1 stratumDim alpha := by
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let n := Module.finrank ℝ
    (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
  obtain ⟨r, hr, harea⟩ := exists_owned_actualZeroSlice_weighted_area
    data hclean x howner alpha hx
  refine ⟨r, hr, ?_⟩
  intro cell hcell hmeas
  obtain ⟨howned, _hmap, hweighted⟩ := harea cell hcell hmeas
  let principal : NSRSAmbient d → ℝ := fun z =>
    data.gaussianWeight z / data.normalGram z
  have hgram : Measurable data.normalGram := by
    unfold NSRSFibreSkeleton.normalGram
    exact measurable_normalGramFactor_rankSelectedNormalRestriction data.forward hclean.1
  have hprincipal : Measurable principal :=
    (measurable_gaussianWeight data).div hgram
  have heq := hweighted (fun z => ENNReal.ofReal (principal z)) hprincipal.ennreal_ofReal
  have himage : actualZeroSlice data hclean x '' cell ⊆ data.stratum alpha := by
    rintro z ⟨t, ht, rfl⟩
    exact howned t ht
  have hpoint : ∀ z ∈ actualZeroSlice data hclean x '' cell,
      ENNReal.ofReal (principal z) ≤
        ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z) := by
    intro z hz
    exact ENNReal.ofReal_le_ofReal
      (gaussian_div_normalGram_le_closedGridDerivedIntrinsicGqIntegrand
        q data hclean.1 z
          (VPSP.P2NSRSNormalGramBase.normalGram_pos_on_stratum data alpha (himage hz)))
  rw [hdim]
  change (∫⁻ t in cell,
      ENNReal.ofReal (normalGramFactor (actualTangentMap data hclean x (p0.fst, t))) *
        ENNReal.ofReal (principal (actualZeroSlice data hclean x t))
        ∂Measure.euclideanHausdorffMeasure n) ≤ _
  rw [← heq]
  unfold closedGridIntrinsicGqStratumMass
  calc
    (∫⁻ z in actualZeroSlice data hclean x '' cell,
        ENNReal.ofReal (principal z) ∂Measure.euclideanHausdorffMeasure n) ≤
      ∫⁻ z in actualZeroSlice data hclean x '' cell,
        ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z)
          ∂Measure.euclideanHausdorffMeasure n := by
      apply setLIntegral_mono
        (measurable_closedGridIntrinsicGqBudgetIntegrand q data hclean.1)
      exact hpoint
    _ ≤ ∫⁻ z in data.stratum alpha,
        ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z)
          ∂Measure.euclideanHausdorffMeasure n :=
      lintegral_mono_set himage
    _ = ∫⁻ z in data.stratum alpha,
        ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z)
          ∂Measure.euclideanHausdorffMeasure (stratumDim alpha) := by
      rw [hdim]

/-- A finite promoted global budget therefore makes the complete actual
zero-slice principal charge finite on every measurable subcell of the same
derived owned ball.  This is the normal-cancelled Jacobian integrability
statement available before finite-noise normal-tail transport. -/
theorem exists_owned_actualZeroSlice_principalCharge_ne_top_of_budget
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (stratumDim : ι → ℕ)
    (hbudget : HasClosedGridIntrinsicGqBudget q data hclean.1 stratumDim)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (hdim : stratumDim alpha = Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) :
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    ∃ r > 0, ∀ cell ⊆ closedBall p0.snd r, MeasurableSet cell →
      (∫⁻ t in cell, actualZeroSlicePrincipalChargeIntegrand data hclean x t
        ∂Measure.euclideanHausdorffMeasure (stratumDim alpha)) ≠ ∞ := by
  obtain ⟨r, hr, hbound⟩ :=
    exists_owned_actualZeroSlice_principalCharge_le_gqStratumMass
      q data hclean howner stratumDim alpha hx hdim
  refine ⟨r, hr, ?_⟩
  intro cell hcell hmeas
  exact ne_top_of_le_ne_top
    (closedGridIntrinsicGqStratumMass_ne_top hbudget alpha)
    (hbound cell hcell hmeas)

end

end VPSP.N1GenericActualZeroSliceGqCharge20260925

#print axioms VPSP.N1GenericActualZeroSliceGqCharge20260925.exists_owned_actualZeroSlice_principalCharge_le_gqStratumMass
#print axioms VPSP.N1GenericActualZeroSliceGqCharge20260925.exists_owned_actualZeroSlice_principalCharge_ne_top_of_budget
