import Research.NoiseSelectedRectification.P2NSRSFixedNormalGram

namespace VPSP.P2LiveNormalGramContinuity

open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFixedNormalGram

noncomputable section

theorem continuousOn_liveNormalGramFactor_of_kernel_eq
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) (s : Set E)
    (hker : ∀ z ∈ s, (fderiv ℝ f x).toLinearMap.ker =
      (fderiv ℝ f z).toLinearMap.ker) :
    ContinuousOn (fun z => normalGramFactor (submersionNormalRestriction f z)) s := by
  have hfixed : ContinuousOn (fixedNormalGramFactor f x) s :=
    (continuous_fixedNormalGramFactor f hf x).continuousOn
  apply hfixed.congr
  intro z hz
  exact (fixedNormalGramFactor_eq_liveNormalGram_of_fderiv_ker_eq f x z
    (hker z hz)).symm

end
end VPSP.P2LiveNormalGramContinuity

#print axioms VPSP.P2LiveNormalGramContinuity.continuousOn_liveNormalGramFactor_of_kernel_eq
