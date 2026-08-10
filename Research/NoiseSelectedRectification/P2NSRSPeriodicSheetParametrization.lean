import Research.NoiseSelectedRectification.P2NSRSPeriodicSheetEnvelope
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Literal isometric parametrization of the periodic sheet

The intrinsic budget is measured on the concrete sheet stratum in Euclidean
`Plane`, not on an informal copy of the real line.  This module identifies the
two by an explicit isometric embedding before any change-of-measure claim.
-/

namespace VPSP.P2NSRSPeriodicSheetParametrization

open Set
open MeasureTheory
open scoped ENNReal MeasureTheory
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicNormalGram

noncomputable section

/-- The literal Euclidean parametrization of the sheet. -/
def periodicSheetParam (s : ℝ) : Plane :=
  s • EuclideanSpace.basisFun (Fin 2) ℝ 0

/-- The parametrization agrees with the raw witness notation after the
already-certified transport into Euclidean `Plane`. -/
theorem periodicSheetParam_eq_literalPoint (s : ℝ) :
    periodicSheetParam s = pairToPlane (periodicSheetPoint s) := by
  rw [periodicSheetParam, periodicPlane_basis_zero_eq_pairToPlane]
  rw [← pairToPlane_smul]
  simp [periodicSheetPoint]

/-- The sheet parameter is a genuine Euclidean isometry. -/
theorem periodicSheetParam_isometry : Isometry periodicSheetParam := by
  intro s t
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
  congr 1
  change ‖s • EuclideanSpace.basisFun (Fin 2) ℝ 0 -
      t • EuclideanSpace.basisFun (Fin 2) ℝ 0‖ = ‖s - t‖
  rw [← sub_smul, norm_smul]
  simp

/-- The range of the named parameter is exactly the literal sheet stratum
used by `periodicNSRSSkeleton`, not merely a subset of the zero fibre. -/
theorem range_periodicSheetParam_eq_sheetStratum :
    Set.range periodicSheetParam = periodicPlaneStratum (Sum.inl ()) := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    change (planeToPair (periodicSheetParam s)).2 = 0
    rw [periodicSheetParam_eq_literalPoint, planeToPair_pairToPlane]
    simp [periodicSheetPoint]
  · intro hx
    change (planeToPair x).2 = 0 at hx
    refine ⟨(planeToPair x).1, ?_⟩
    calc
      periodicSheetParam (planeToPair x).1 =
          pairToPlane (periodicSheetPoint (planeToPair x).1) :=
        periodicSheetParam_eq_literalPoint _
      _ = pairToPlane ((planeToPair x).1, 0) := by
        simp [periodicSheetPoint]
      _ = pairToPlane (planeToPair x) := by
        apply congrArg pairToPlane
        ext <;> simp [hx]
      _ = x := pairToPlane_planeToPair x

/-- The project-normalized one-dimensional Hausdorff measure on the literal
sheet is exactly the pushforward of the same normalized measure on the real
parameter line.  This is the measure bridge needed for the N2 integral, and
uses the proved isometry plus exact range identity rather than an a.e. coarea
substitution. -/
theorem map_euclideanHausdorffMeasure_periodicSheetParam :
    Measure.map periodicSheetParam (Measure.euclideanHausdorffMeasure 1 : Measure ℝ) =
      (Measure.euclideanHausdorffMeasure 1 : Measure Plane).restrict
        (periodicPlaneStratum (Sum.inl ())) := by
  rw [← range_periodicSheetParam_eq_sheetStratum]
  exact periodicSheetParam_isometry.map_euclideanHausdorffMeasure

/-- In the scalar parameter domain the project's Euclidean-normalized
one-dimensional Hausdorff measure is ordinary Lebesgue volume. -/
theorem euclideanHausdorffMeasure_one_real_eq_volume :
    (Measure.euclideanHausdorffMeasure 1 : Measure ℝ) = volume := by
  simpa using (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℝ))

/-- The scalar Gaussian majorant appearing in the live sheet envelope is
Lebesgue integrable.  The proof invokes Mathlib's Gaussian integral theorem
at its actual coefficient (1/2), rather than an unproved tail heuristic. -/
theorem integrable_realGaussian_halfSq :
    Integrable (fun s : ℝ => Real.exp (-(s ^ 2) / 2)) volume := by
  have h := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)
  convert h using 1
  ext s
  congr 1
  ring

/-- Every fixed-exponent scalar envelope from the live sheet `G_q` bound has
a finite nonnegative Lebesgue integral. -/
theorem lintegral_ofReal_periodicSheetGaussianEnvelope_ne_top (q : ℕ) :
    (∫⁻ s : ℝ,
      ENNReal.ofReal ((1 + (108 : ℝ) ^ q + (54 : ℝ) ^ q + (162 : ℝ) ^ q) *
        Real.exp (-(s ^ 2) / 2)) ∂volume) ≠ ∞ := by
  let C : ℝ := 1 + (108 : ℝ) ^ q + (54 : ℝ) ^ q + (162 : ℝ) ^ q
  have hC : 0 ≤ C := by positivity
  have hint : Integrable (fun s : ℝ => C * Real.exp (-(s ^ 2) / 2)) volume :=
    (integrable_realGaussian_halfSq.const_mul C)
  refine (lintegral_ofReal_ne_top_iff_integrable hint.aestronglyMeasurable ?_).2 ?_
  · exact Filter.Eventually.of_forall fun s => mul_nonneg hC (Real.exp_pos _).le
  · simpa [C] using hint

end

end VPSP.P2NSRSPeriodicSheetParametrization

#print axioms VPSP.P2NSRSPeriodicSheetParametrization.periodicSheetParam_isometry
#print axioms VPSP.P2NSRSPeriodicSheetParametrization.range_periodicSheetParam_eq_sheetStratum
#print axioms VPSP.P2NSRSPeriodicSheetParametrization.map_euclideanHausdorffMeasure_periodicSheetParam
#print axioms VPSP.P2NSRSPeriodicSheetParametrization.euclideanHausdorffMeasure_one_real_eq_volume
#print axioms VPSP.P2NSRSPeriodicSheetParametrization.integrable_realGaussian_halfSq
#print axioms VPSP.P2NSRSPeriodicSheetParametrization.lintegral_ofReal_periodicSheetGaussianEnvelope_ne_top
