import Research.NoiseSelectedRectification.P1FiniteDimensionalSubmersionNormal
import Mathlib.Analysis.Calculus.ContDiff.Deriv

namespace VPSP.P2SurjectiveNormalGramContinuity

open VPSP.P1FiniteDimensionalSubmersionNormal VPSP.P1RectangularNormalGram

noncomputable section

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem normDet_adjoint_of_finrank_eq (A : E →L[ℝ] F)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) :
    A.adjoint.toLinearMap.normDet = A.toLinearMap.normDet := by
  let bE := stdOrthonormalBasis ℝ E
  let bF : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ F :=
    hdim.symm ▸ stdOrthonormalBasis ℝ F
  rw [LinearMap.normDet_eq_norm_det_toMatrix A.toLinearMap bE bF,
    LinearMap.normDet_eq_norm_det_toMatrix A.adjoint.toLinearMap bF bE]
  rw [← ContinuousLinearMap.adjoint_toLinearMap,
    LinearMap.toMatrix_adjoint, Matrix.det_conjTranspose]
  simp

theorem normalRestriction_comp_adjoint (A : E →L[ℝ] F) :
    (canonicalNormalRestriction A).comp (canonicalNormalRestriction A).adjoint =
      A.comp A.adjoint := by
  ext y
  have hy : A.adjoint y ∈ canonicalNormalSpace A := by
    rw [canonicalNormalSpace_eq_adjoint_range,
      ContinuousLinearMap.adjoint_toLinearMap]
    exact ⟨y, rfl⟩
  simp only [canonicalNormalRestriction, ContinuousLinearMap.adjoint_comp,
    Submodule.adjoint_subtypeL, ContinuousLinearMap.comp_apply]
  exact congrArg (fun n : canonicalNormalSpace A => A (n : E))
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (⟨A.adjoint y, hy⟩ : canonicalNormalSpace A))

theorem normalGram_sq_eq_det_comp_adjoint (A : E →L[ℝ] F)
    (hA : A.toLinearMap.range = ⊤) :
    normalGramFactor (canonicalNormalRestriction A) ^ 2 = (A.comp A.adjoint).det := by
  have hdim := finrank_canonicalNormalSpace_eq_finrank_codomain A hA
  have hnorm := normDet_adjoint_of_finrank_eq (canonicalNormalRestriction A) hdim
  have hsq := normalGramFactor_sq_eq_det_adjoint_comp (canonicalNormalRestriction A).adjoint
  rw [ContinuousLinearMap.adjoint_adjoint, normalRestriction_comp_adjoint] at hsq
  simpa only [normalGramFactor, hnorm] using hsq

theorem normalGram_eq_sqrt_det_comp_adjoint (A : E →L[ℝ] F)
    (hA : A.toLinearMap.range = ⊤) :
    normalGramFactor (canonicalNormalRestriction A) = √((A.comp A.adjoint).det) := by
  rw [← normalGram_sq_eq_det_comp_adjoint A hA, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (normalGramFactor_nonneg _)]

theorem continuous_codomainGramDet {T : Type*} [TopologicalSpace T]
    (A : T → E →L[ℝ] F) (hA : Continuous A) :
    Continuous (fun t => ((A t).comp (A t).adjoint).det) := by
  have hadj : Continuous (fun t => (A t).adjoint) :=
    ContinuousLinearMap.adjoint.continuous.comp hA
  have houter := (ContinuousLinearMap.compL ℝ F E F).continuous.comp hA
  exact ContinuousLinearMap.continuous_det.comp (houter.clm_apply hadj)

theorem continuousOn_normalGram_of_surjective {T : Type*} [TopologicalSpace T]
    (A : T → E →L[ℝ] F) (hA : Continuous A) (s : Set T)
    (hs : ∀ t ∈ s, (A t).toLinearMap.range = ⊤) :
    ContinuousOn (fun t => normalGramFactor (canonicalNormalRestriction (A t))) s := by
  have hcont := (continuous_codomainGramDet A hA).sqrt.continuousOn (s := s)
  apply hcont.congr
  intro t ht
  exact normalGram_eq_sqrt_det_comp_adjoint (A t) (hs t ht)

theorem continuousOn_liveNormalGram_of_submersion
    (f : E → F) (hf : ContDiff ℝ 1 f) (s : Set E)
    (hs : ∀ x ∈ s, (fderiv ℝ f x).toLinearMap.range = ⊤) :
    ContinuousOn (fun x => normalGramFactor (submersionNormalRestriction f x)) s :=
  continuousOn_normalGram_of_surjective (fderiv ℝ f)
    (hf.continuous_fderiv (by norm_num)) s hs

end
end VPSP.P2SurjectiveNormalGramContinuity

#print axioms VPSP.P2SurjectiveNormalGramContinuity.normDet_adjoint_of_finrank_eq
#print axioms VPSP.P2SurjectiveNormalGramContinuity.normalRestriction_comp_adjoint
#print axioms VPSP.P2SurjectiveNormalGramContinuity.normalGram_eq_sqrt_det_comp_adjoint
#print axioms VPSP.P2SurjectiveNormalGramContinuity.continuousOn_liveNormalGram_of_submersion
