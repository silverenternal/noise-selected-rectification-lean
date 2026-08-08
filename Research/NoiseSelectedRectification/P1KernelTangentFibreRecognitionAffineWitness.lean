import Research.NoiseSelectedRectification.P1KernelTangentFibreRecognition

/-!
# Concrete rank-deficient witness for the clean-chart recognition bridge

The local clean-chart bridge is not left as an uninstantiated record.  This
file gives a rank-one residual from `R²` to `R²`: its original fibre is a
one-dimensional line while the output derivative is rank deficient.  The
ordinary fibre chart has derivative image exactly `ker DF(0)`, so it enters
the public original-kernel interface and yields the derived local
projected/original-fibre compatibility certificate.

This is a sanity witness for the theorem interface, not evidence for the
nonlinear noncompact P1 theorem.
-/

namespace VPSP.P1KernelTangentFibreRecognitionAffineWitness

open Filter Set Topology
open VPSP.P1ProjectedFibreCompatibility
open VPSP.P1KernelTangentFibreRecognition
open VPSP.P1KernelTangentFibreRecognition.KernelTangentOriginalFibreParametrization
open VPSP.P1KernelTangentFibreRecognition.KernelTangentOriginalFibreParametrization.AbstractTangentOriginalFibreParametrization
open VPSP.P1KernelTangentFibreRecognition.KernelTangentOriginalFibreParametrization.AbstractTangentOriginalFibreParametrization.StrictOriginalFibreChartAt
open VPSP.P1KernelTangentFibreRecognition.KernelTangentOriginalFibreParametrization.AbstractTangentOriginalFibreParametrization.StrictOriginalFibreChartAt.StrictOriginalFibreChartAtOriginalKernel

noncomputable section

/-- The Euclidean plane is used rather than the max-norm product type. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The rank-one residual `(u,v) ↦ (u,0)`. -/
def rankOneForward : Plane →L[ℝ] Plane :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight
    (EuclideanSpace.basisFun (Fin 2) ℝ 0)

/-- The actual one-dimensional fibre chart through the origin. -/
def rankOneFibreChart : ℝ →L[ℝ] Plane :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight
    (EuclideanSpace.basisFun (Fin 2) ℝ 1)

theorem rankOneForward_apply (z : Plane) :
    rankOneForward z = EuclideanSpace.single 0 (z 0) := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  ext i
  fin_cases i <;> simp [rankOneForward, EuclideanSpace.basisFun_apply]

theorem rankOneFibreChart_apply (t : ℝ) :
    rankOneFibreChart t = EuclideanSpace.single 1 t := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  ext i
  fin_cases i <;> simp [rankOneFibreChart, EuclideanSpace.basisFun_apply]

theorem rankOneFibreChart_injective : Function.Injective rankOneFibreChart := by
  intro a b hab
  have hone := congrArg (fun z : Plane => z 1) hab
  simpa [rankOneFibreChart_apply] using hone

theorem fderiv_rankOneForward_zero :
    fderiv ℝ rankOneForward (0 : Plane) = rankOneForward :=
  rankOneForward.hasFDerivAt.fderiv

/-- The literal derivative image of the line chart is the original tangent
kernel.  This is the standard embedded-fibre chart condition used by the
public bridge. -/
theorem rankOneFibreChart_range_eq_originalKernel :
    rankOneFibreChart.toLinearMap.range =
      (fderiv ℝ rankOneForward (0 : Plane)).toLinearMap.ker := by
  rw [fderiv_rankOneForward_zero]
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    change rankOneForward (rankOneFibreChart t) = 0
    rw [rankOneFibreChart_apply, rankOneForward_apply]
    simp
  · intro hz
    change rankOneForward z = 0 at hz
    refine ⟨z 1, ?_⟩
    apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
    ext i
    fin_cases i
    · have hzero := congrArg (fun q : Plane => q 0) hz
      simpa [rankOneFibreChart_apply, rankOneForward_apply] using hzero.symm
    · simp [rankOneFibreChart_apply]

/-- A non-vacuous instance of the ordinary clean-chart interface.  The chart
is fibre-valued on all parameter values, so no local image equality is
supplied by hand. -/
noncomputable def rankOneStrictOriginalKernelChart :
    StrictOriginalFibreChartAtOriginalKernel rankOneForward rankOneForward.contDiff
      (0 : Plane) ℝ where
  parametrization := rankOneFibreChart
  parameter_domain := Set.univ
  isOpen_parameter_domain := isOpen_univ
  zero_mem_parameter_domain := mem_univ _
  value_zero := by
    rw [rankOneFibreChart_apply]
    simp
  maps_to_originalFibre := by
    intro t _
    change rankOneForward (rankOneFibreChart t) = rankOneForward 0
    rw [rankOneFibreChart_apply, rankOneForward_apply]
    simp [rankOneForward_apply]
  derivative := rankOneFibreChart
  hasStrictFDerivAt := rankOneFibreChart.hasStrictFDerivAt
  derivative_injective := rankOneFibreChart_injective
  derivative_range_eq_original_kernel := rankOneFibreChart_range_eq_originalKernel

/-- The public theorem now certifies local equality of the original and
frozen-projected fibres for this genuinely rank-deficient residual. -/
theorem rankOne_hasLocalProjectedFibreCompatibility :
    HasLocalProjectedFibreCompatibility rankOneForward (0 : Plane) :=
  hasLocalProjectedFibreCompatibility_of_originalKernelChart
    (f := rankOneForward) rankOneForward.contDiff (0 : Plane) ℝ
    rankOneStrictOriginalKernelChart

end

end VPSP.P1KernelTangentFibreRecognitionAffineWitness

#print axioms VPSP.P1KernelTangentFibreRecognitionAffineWitness.rankOneFibreChart_range_eq_originalKernel
#print axioms VPSP.P1KernelTangentFibreRecognitionAffineWitness.rankOne_hasLocalProjectedFibreCompatibility
