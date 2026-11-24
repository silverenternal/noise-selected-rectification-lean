import Research.NoiseSelectedRectification.R7TaggedDensityFiniteness20260923
import Research.NoiseSelectedRectification.R7WithDensityToRealAPIAtom20260923
import Research.NoiseSelectedRectification.R7TaggedComplementMassTransport20260923
import Research.NoiseSelectedRectification.R7SelectedRootConditionalCandidateTV20260923

/-!
# R7 tagged real-density mass atoms

These are the finite-density interface between the exact tagged `withDensity`
representations and real Bochner integrals on the natural tagged reference.
They state mass identities only; no setwise-TV identification is made here.
-/
namespace VPSP.R7TaggedRealDensityMassAtoms20260923

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal
open VPSP.R7SelectedRootTaggedCandidateDensity20260923
  VPSP.R7TaggedTargetCommonReference20260923
  VPSP.R7TaggedDensityFiniteness20260923
  VPSP.R7TaggedComplementMassTransport20260923
  VPSP.R7SelectedRootTaggedHeadPreimage20260923
  VPSP.R7SelectedRootPhysicalHeadCandidate20260923
  VPSP.R7SelectedRootConditionalCandidateTV20260923
  VPSP.R7FullPosteriorCoordinateBridge20260923
  VPSP.R7ScalarPhysicalPosteriorObjects20260923
  VPSP.R7SelectedRootTaggedRestrictionTransport20260923
noncomputable section

private lemma D_ae_lt_top (L beta : ℝ) :
    ∀ᵐ a ∂r7TaggedTargetReference, D L beta a < ⊤ :=
  Filter.Eventually.of_forall fun a => lt_top_iff_ne_top.mpr (D_ne_top L beta a)

private lemma measQ (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    Measurable (Q L beta T n) := by
  unfold Q
  exact ((measD L beta).indicator (measurableSet_r7TaggedSelectedRootHead T n)).const_smul _

private lemma Q_ae_lt_top (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (h : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n) :
    ∀ᵐ a ∂r7TaggedTargetReference, Q L beta T n a < ⊤ :=
  Filter.Eventually.of_forall fun a => lt_top_iff_ne_top.mpr (Q_ne_top L beta T n h a)

/-- The real form of the full tagged density has total mass one. -/
theorem integral_D_toReal_eq_one (L beta : ℝ) :
    (∫ a, (D L beta a).toReal ∂r7TaggedTargetReference) = 1 := by
  rw [integral_toReal (measD L beta).aemeasurable (D_ae_lt_top L beta)]
  rw [← setLIntegral_univ, ← withDensity_apply (D L beta) MeasurableSet.univ,
    ← full L beta, r7NormalizedFullTaggedTargetMeasure_univ]
  norm_num

/-- The real form of the selected tagged candidate density has total mass one. -/
theorem integral_Q_toReal_eq_one (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (h : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n) :
    (∫ a, (Q L beta T n a).toReal ∂r7TaggedTargetReference) = 1 := by
  rw [integral_toReal (measQ L beta T n).aemeasurable
    (Q_ae_lt_top L beta T n h)]
  rw [← setLIntegral_univ, ← withDensity_apply (Q L beta T n) MeasurableSet.univ,
    ← cand L beta T n h]
  rw [Measure.map_apply (measurable_r7PhysicalToTaggedMap L beta) MeasurableSet.univ]
  simp only [Set.preimage_univ]
  rw [r7SelectedRootPhysicalCandidateMeasure_univ L beta T n h]
  norm_num

/-- The real full tagged density on the omitted tagged head is exactly the
omitted physical posterior probability. -/
theorem integral_D_toReal_on_taggedHead_compl_eq_physicalOmittedMass
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    (∫ a in (r7TaggedSelectedRootHead T n)ᶜ, (D L beta a).toReal
      ∂r7TaggedTargetReference) =
      (scalarPhysicalPosteriorMeasure L beta
        (r7SelectedRootPhysicalHead T n)ᶜ).toReal := by
  rw [integral_toReal ((measD L beta).aemeasurable.restrict)
    (ae_restrict_of_ae (D_ae_lt_top L beta))]
  rw [← withDensity_apply (D L beta)
    (measurableSet_r7TaggedSelectedRootHead T n).compl, ← full L beta]
  exact congrArg ENNReal.toReal
    (normalizedFullTaggedTarget_taggedHead_compl_eq_physicalPosterior_head_compl L beta T n)

end
end VPSP.R7TaggedRealDensityMassAtoms20260923

#print axioms VPSP.R7TaggedRealDensityMassAtoms20260923.integral_D_toReal_eq_one
#print axioms VPSP.R7TaggedRealDensityMassAtoms20260923.integral_Q_toReal_eq_one
#print axioms VPSP.R7TaggedRealDensityMassAtoms20260923.integral_D_toReal_on_taggedHead_compl_eq_physicalOmittedMass
