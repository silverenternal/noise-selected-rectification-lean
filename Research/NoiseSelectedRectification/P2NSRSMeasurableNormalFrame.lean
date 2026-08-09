import Research.NoiseSelectedRectification.P2NSRSCleanStratumCompatibility

/-!
# Derived Borel normal frame for NSR-S

This N1 node connects the already formalized derivative-adjoint
Gram--Schmidt construction directly to the literal NSR-S residual.  It does
not store a frame in the skeleton and makes no false constant-codimension
claim: the total `Fin m` family is Borel everywhere, while its active
subfamily is the orthonormal frame of the true derivative normal space.
-/

namespace VPSP.P2NSRSMeasurableNormalFrame

open Set
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1GeneralBorelOrthonormalNormalFrame
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton

noncomputable section

/-- The entire finite normal-frame candidate is Borel and is derived from
the actual `fderiv` of `data.forward`; no stratum-local frame field is an
NSR-S input. -/
theorem measurable_total_normalFrame
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) :
    Measurable (fun x => borelOrthonormalNormalFrame data.forward x) := by
  exact measurable_borelOrthonormalNormalFrame data.forward
    (hclean.1.of_le (by norm_num))

/-- At every literal stratum point, the active part of the Borel total frame
is orthonormal.  The statement deliberately permits the active index subtype
to vary with `x`; this is the correct variable-codimension formulation. -/
theorem active_normalFrame_orthonormal_on_stratum
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (_hclean : HasCleanStratumCompatibility data)
    (alpha : ι) {x : NSRSAmbient d} (_hx : x ∈ data.stratum alpha) :
    Orthonormal ℝ
      (fun i : {i : Fin m | borelOrthonormalNormalFrame data.forward x i ≠ 0} =>
        borelOrthonormalNormalFrame data.forward x i) := by
  exact active_borelOrthonormalNormalFrame_orthonormal data.forward x

/-- The same active frame spans exactly the true normal space of the actual
derivative.  Together with N0's Gram identity this fixes the normal geometry
without selecting a minor or a chart-specific basis. -/
theorem active_normalFrame_span_eq_trueNormal_on_stratum
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (_hclean : HasCleanStratumCompatibility data)
    (alpha : ι) {x : NSRSAmbient d} (_hx : x ∈ data.stratum alpha) :
    Submodule.span ℝ
      (Set.range (fun i : {i : Fin m | borelOrthonormalNormalFrame data.forward x i ≠ 0} =>
        borelOrthonormalNormalFrame data.forward x i)) =
      submersionNormalSpace data.forward x := by
  exact span_active_borelOrthonormalNormalFrame_eq_submersionNormalSpace data.forward x

end

end VPSP.P2NSRSMeasurableNormalFrame

#print axioms VPSP.P2NSRSMeasurableNormalFrame.measurable_total_normalFrame
#print axioms VPSP.P2NSRSMeasurableNormalFrame.active_normalFrame_orthonormal_on_stratum
#print axioms VPSP.P2NSRSMeasurableNormalFrame.active_normalFrame_span_eq_trueNormal_on_stratum
