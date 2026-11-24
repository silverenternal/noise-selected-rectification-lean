import Mathlib.MeasureTheory.VectorMeasure.Decomposition.JordanSub

/-!
# R7 signed-measure variation API atom

This file records Mathlib's exact Jordan-decomposition convention for the
signed difference of two finite measures.  Its half-variation-at-universe
quantity is deliberately distinct from the project's density-specific
`physicalDensityTV`: relating them needs a common-reference density theorem.
-/

namespace VPSP.R7SignedMeasureVariationAPIAtom20260923

open MeasureTheory
open scoped ENNReal
noncomputable section

/-- Half of the mass of Mathlib's signed total-variation measure at `univ`.
For probability measures this is the usual convention behind setwise total
variation, but this definition makes no supremum or density identification. -/
def signedHalfVariationAtUniv {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] : ℝ :=
  (1 / 2 : ℝ) *
    ((μ.toSignedMeasure - ν.toSignedMeasure).totalVariation Set.univ).toReal

/-- Mathlib's Jordan-subtraction API computes the variation of a finite
measure difference as the sum of the two positive measure subtractions. -/
theorem signedMeasure_totalVariation_sub_eq_measureSub_add_symm
    {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation =
      (μ - ν) + (ν - μ) := by
  rw [SignedMeasure.totalVariation, Measure.toJordanDecomposition_toSignedMeasure_sub]
  rfl

/-- Consequently the explicit half-variation convention is a half times the
sum of the two measure-subtraction masses. -/
theorem signedHalfVariationAtUniv_sub_eq_measureSub_masses
    {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    signedHalfVariationAtUniv μ ν =
      (1 / 2 : ℝ) * (((μ - ν) Set.univ + (ν - μ) Set.univ).toReal) := by
  unfold signedHalfVariationAtUniv
  rw [signedMeasure_totalVariation_sub_eq_measureSub_add_symm, Measure.add_apply]

end
end VPSP.R7SignedMeasureVariationAPIAtom20260923

#print axioms VPSP.R7SignedMeasureVariationAPIAtom20260923.signedMeasure_totalVariation_sub_eq_measureSub_add_symm
#print axioms VPSP.R7SignedMeasureVariationAPIAtom20260923.signedHalfVariationAtUniv_sub_eq_measureSub_masses
