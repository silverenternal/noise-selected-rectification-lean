import Research.NoiseSelectedRectification.P2NSRSCanonicalNormalTangentSections
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Product Fubini for Borel canonical NSR-S subcells

This is the measure-theoretic part of the proposed relative-coarea bridge.
It applies Fubini to the actual Borel pullback of an allocated subcell in the
raw normal/tangent product coordinates.  It does not identify the product
Lebesgue measure with physical volume after the nonlinear chart, and it does
not compare the zero-normal section with Hausdorff measure.
-/

namespace VPSP.P2NSRSCanonicalSubcellFubini

open MeasureTheory Set
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSCleanStratumCompatibility VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSCanonicalCellCover
open VPSP.P2NSRSCanonicalNormalTangentSections

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- The Fubini rule needed for an allocated coordinate subcell.  The section
measurability premise is deliberately explicit: for canonical subcells it is
provided by `measurableSet_canonicalOwnedTangentSection`. -/
theorem integralOn_productSubcell_eq_iterated_sections
    {A T : Type*} [MeasurableSpace A] [MeasurableSpace T]
    {mu : Measure A} {nu : Measure T} [SFinite mu] [SFinite nu]
    (B : Set (A × T)) (hB : MeasurableSet B)
    (hsection : ∀ a, MeasurableSet {t | (a, t) ∈ B})
    (g : A × T → ℝ) (hg : IntegrableOn g B (mu.prod nu)) :
    ∫ p in B, g p ∂(mu.prod nu) =
      ∫ a, ∫ t in {t | (a, t) ∈ B}, g (a, t) ∂nu ∂mu := by
  have hgi : Integrable (B.indicator g) (mu.prod nu) :=
    hg.integrable_indicator hB
  calc
    ∫ p in B, g p ∂(mu.prod nu) = ∫ p, B.indicator g p ∂(mu.prod nu) :=
      (integral_indicator hB).symm
    _ = ∫ a, ∫ t, B.indicator g (a, t) ∂nu ∂mu :=
      MeasureTheory.integral_prod (B.indicator g) hgi
    _ = ∫ a, ∫ t in {t | (a, t) ∈ B}, g (a, t) ∂nu ∂mu := by
      apply integral_congr_ae
      filter_upwards [] with a
      rw [← integral_indicator (hsection a)]
      apply integral_congr_ae
      filter_upwards [] with t
      by_cases h : (a, t) ∈ B <;> simp [h]

/-- Canonical Borel subcells meet exactly the measurable-domain hypotheses of
`integralOn_productSubcell_eq_iterated_sections`.  Applying that theorem
still requires an independently proved integrability bound for the chosen
weight. -/
theorem canonicalOwnedCoordinateSubcell_fubini_admissible
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (x : data.stratum alpha) (r c : ℝ)
    (hcertificate : IsCanonicalOwnedCOVCell data hclean alpha x r c)
    {cell : Set (NSRSAmbient d)}
    (hcell : MeasurableSet cell)
    (hsub : cell ⊆ localCOVCellSource (x : NSRSAmbient d) r) :
    let B := canonicalOwnedCoordinateSubcell data hclean (x : NSRSAmbient d) cell
    MeasurableSet B ∧ ∀ a, MeasurableSet {t | (a, t) ∈ B} := by
  dsimp
  constructor
  · exact measurableSet_canonicalOwnedCoordinateSubcell data hclean howner alpha x r c
      hcertificate hcell hsub
  · intro a
    exact measurableSet_canonicalOwnedTangentSection data hclean howner alpha x r c
      hcertificate a hcell hsub

/-- The preceding integrand is exactly the restriction to the Borel tangent
section at each normal coordinate.  This is a pointwise identity, so it adds
no almost-everywhere or density assumption. -/
theorem canonicalOwnedCoordinateSubcell_indicator_eq_tangentSection_indicator
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (cell : Set (NSRSAmbient d))
    (g : (fderiv ℝ data.forward x).toLinearMap.range ×
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker → ℝ)
    (a : (fderiv ℝ data.forward x).toLinearMap.range)
    (t : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) :
    (canonicalOwnedCoordinateSubcell data hclean x cell).indicator g (a, t) =
      (canonicalOwnedTangentSection data hclean x a cell).indicator
        (fun t => g (a, t)) t := by
  by_cases h : (a, t) ∈ canonicalOwnedCoordinateSubcell data hclean x cell <;>
    simp [canonicalOwnedTangentSection, h]

end
end VPSP.P2NSRSCanonicalSubcellFubini

#print axioms VPSP.P2NSRSCanonicalSubcellFubini.integralOn_productSubcell_eq_iterated_sections
#print axioms VPSP.P2NSRSCanonicalSubcellFubini.canonicalOwnedCoordinateSubcell_fubini_admissible
#print axioms VPSP.P2NSRSCanonicalSubcellFubini.canonicalOwnedCoordinateSubcell_indicator_eq_tangentSection_indicator
