import Research.NoiseSelectedRectification.G2_2AffineSelectedSourceLocalBall20260924

namespace VPSP.G2_2StrictIFTSelectedSourceImplementationAudit20260924

open Set Metric Topology
open scoped NNReal

noncomputable section

variable {𝕜 E F : Type*}
  [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The source produced by the strict inverse-function constructor is exactly
its `Classical.choose`d approximating open neighborhood. -/
theorem strictIFT_source_eq_chosen_approximatingNeighborhood
    {f : E → F} {f' : E ≃L[𝕜] F} {a : E}
    [CompleteSpace E]
    (hf : HasStrictFDerivAt f (f' : E →L[𝕜] F) a) :
    (hf.toOpenPartialHomeomorph f).source =
      Classical.choose hf.approximates_deriv_on_open_nhds := by
  rfl

/-- All properties exposed by the constructor for that source are those of
one existentially selected approximation witness. -/
theorem chosen_approximatingNeighborhood_spec
    {f : E → F} {f' : E ≃L[𝕜] F} {a : E}
    (hf : HasStrictFDerivAt f (f' : E →L[𝕜] F) a) :
    a ∈ Classical.choose hf.approximates_deriv_on_open_nhds ∧
      IsOpen (Classical.choose hf.approximates_deriv_on_open_nhds) ∧
      ApproximatesLinearOn f (f' : E →L[𝕜] F)
        (Classical.choose hf.approximates_deriv_on_open_nhds)
        (‖(f'.symm : F →L[𝕜] E)‖₊⁻¹ / 2) := by
  exact Classical.choose_spec hf.approximates_deriv_on_open_nhds

end
end VPSP.G2_2StrictIFTSelectedSourceImplementationAudit20260924

#print axioms VPSP.G2_2StrictIFTSelectedSourceImplementationAudit20260924.strictIFT_source_eq_chosen_approximatingNeighborhood
#print axioms VPSP.G2_2StrictIFTSelectedSourceImplementationAudit20260924.chosen_approximatingNeighborhood_spec
