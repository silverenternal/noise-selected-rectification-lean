import Mathlib

/-!
# N1 external injective area-formula boundary

This file is deliberately an *interface* to the classical injective
finite-dimensional area formula.  The formula itself is not reproved here
and no axiom is introduced: a caller must provide the external equality as a
term.  The theorem only rewrites the Jacobian appearing in that equality by
the pointwise coefficient used by the NSR slice (typically
`normalGramFactor actualTangentMap`).

The compactness and Lipschitz/injectivity hypotheses are recorded explicitly
in the interface so that an evidence file can audit exactly what the external
theorem is being asked to consume.  They are not silently manufactured by
this middleware.
-/

namespace VPSP.P2N1ExternalInjectiveAreaInterface20260926

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace F] [BorelSpace F]

/- The hypotheses below are the exact geometric side conditions normally
   supplied to an injective area theorem.  `harea` is the sole external
   theorem boundary. -/
theorem weighted_image_eq_integral_of_external_injective_area
    {f : E → F} {S : Set E} (c : E → ℝ)
    (hS : MeasurableSet S)
    (_hcompact : IsCompact S)
    (_hlipschitz : ∃ K : NNReal, LipschitzOnWith K f S)
    (_hinjective : Set.InjOn f S)
    (_himage : MeasurableSet (f '' S))
    (hcoeff : ∀ u ∈ S,
      (fderiv ℝ f u).toLinearMap.normDet = c u)
    (harea : μHE[Module.finrank ℝ E] (f '' S) =
      ∫⁻ u in S, ENNReal.ofReal
        (fderiv ℝ f u).toLinearMap.normDet
        ∂(Measure.euclideanHausdorffMeasure (Module.finrank ℝ E))) :
    μHE[Module.finrank ℝ E] (f '' S) =
      ∫⁻ u in S, ENNReal.ofReal (c u)
        ∂(Measure.euclideanHausdorffMeasure (Module.finrank ℝ E)) := by
  rw [harea]
  apply setLIntegral_congr_fun hS
  intro u hu
  exact congrArg ENNReal.ofReal (hcoeff u hu)

/- A convenient certificate record for human/evidence-level auditing.  The
   `area_formula` field remains an explicit input, so this structure carries
   no hidden theorem or axiom. -/
structure ExternalInjectiveAreaCertificate (f : E → F) (S : Set E)
    (c : E → ℝ) : Prop where
  measurable_domain : MeasurableSet S
  compact_domain : IsCompact S
  lipschitz_on : ∃ K : NNReal, LipschitzOnWith K f S
  injective_on : Set.InjOn f S
  measurable_image : MeasurableSet (f '' S)
  coefficient_identity : ∀ u ∈ S,
    (fderiv ℝ f u).toLinearMap.normDet = c u
  external_area_formula :
    μHE[Module.finrank ℝ E] (f '' S) =
      ∫⁻ u in S, ENNReal.ofReal
        (fderiv ℝ f u).toLinearMap.normDet
        ∂(Measure.euclideanHausdorffMeasure (Module.finrank ℝ E))

theorem weighted_image_eq_integral_of_certificate
    {f : E → F} {S : Set E} {c : E → ℝ}
    (hcert : ExternalInjectiveAreaCertificate f S c) :
    μHE[Module.finrank ℝ E] (f '' S) =
      ∫⁻ u in S, ENNReal.ofReal (c u)
        ∂(Measure.euclideanHausdorffMeasure (Module.finrank ℝ E)) := by
  exact weighted_image_eq_integral_of_external_injective_area c
    hcert.measurable_domain hcert.compact_domain hcert.lipschitz_on
    hcert.injective_on hcert.measurable_image hcert.coefficient_identity
    hcert.external_area_formula

end
end VPSP.P2N1ExternalInjectiveAreaInterface20260926

#print axioms VPSP.P2N1ExternalInjectiveAreaInterface20260926.weighted_image_eq_integral_of_external_injective_area
#print axioms VPSP.P2N1ExternalInjectiveAreaInterface20260926.weighted_image_eq_integral_of_certificate
