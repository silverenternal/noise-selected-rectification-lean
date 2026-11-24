import Research.NoiseSelectedRectification.R7SelectedRootTaggedCandidateDensity20260923

/-!
# R7 tagged-density finiteness atoms

These pointwise ENNReal-finiteness facts are the interface needed to pass from
the exact tagged `withDensity` representations to real-valued density
identities.  The positivity premise is the already-verified raw selected-head
mass, transported through the exact tagged-coordinate map.
-/
namespace VPSP.R7TaggedDensityFiniteness20260923
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
open VPSP.R7SelectedRootTaggedCandidateDensity20260923
  VPSP.R7TaggedTargetCommonReference20260923
  VPSP.R7SelectedRootTaggedRestrictionTransport20260923
  VPSP.R7SelectedRootTaggedHeadPreimage20260923
  VPSP.R7SelectedRootPhysicalHeadCandidate20260923
  VPSP.R7NormalizedFiniteWindowTransport20260923
  VPSP.R7FullPosteriorCoordinateBridge20260923
  VPSP.R7PhysicalNormalizerPhaseBridge20260918
  VPSP.R7ScalarPhysicalPosteriorObjects20260923
  VPSP.R7TargetBindDensityBridge20260923
  VPSP.R7SkewBindConditionalTransport20260923
noncomputable section

lemma r7TargetSquareDensity_ne_top (L beta t u : ℝ) :
    r7TargetJointSquareDensity L beta Set.univ t u ≠ ⊤ := by
  unfold r7TargetJointSquareDensity r7TargetSquareDensity
  simp only [Set.indicator_univ]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

lemma taggedDensity_ne_top (L beta : ℝ) (a : (ℝ × ℝ) × ℝ) :
    r7TaggedTargetDensity L beta a ≠ ⊤ :=
  r7TargetSquareDensity_ne_top L beta a.1.1 a.2

lemma D_ne_top (L beta : ℝ) (a : (ℝ × ℝ) × ℝ) : D L beta a ≠ ⊤ := by
  change r7PhysicalNormalizerInv L beta * r7TaggedTargetDensity L beta a ≠ ⊤
  exact ENNReal.mul_ne_top (r7PhysicalNormalizerInv_ne_top L beta)
    (taggedDensity_ne_top L beta a)

lemma r7PhysicalNormalizerInv_pos (L beta : ℝ) :
    0 < r7PhysicalNormalizerInv L beta := by
  unfold r7PhysicalNormalizerInv
  exact ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top

lemma taggedHead_mass_pos_of_rawHead_pos (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (h : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n) :
    0 < r7NormalizedFullTaggedTargetMeasure L beta (r7TaggedSelectedRootHead T n) := by
  rw [← map_r7PhysicalToTagged_posterior_eq_normalizedFullTaggedTarget L beta,
    Measure.map_apply (measurable_r7PhysicalToTaggedMap L beta)
      (measurableSet_r7TaggedSelectedRootHead T n),
    preimage_r7TaggedSelectedRootHead_squareSignJoint_r7NormalSkew]
  rw [scalarPhysicalPosteriorMeasure_eq_normalizerInv_smul_raw, Measure.smul_apply]
  exact ENNReal.mul_pos (ne_of_gt (r7PhysicalNormalizerInv_pos L beta)) (ne_of_gt h)

lemma Q_ne_top (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (h : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n) (a : (ℝ × ℝ) × ℝ) :
    Q L beta T n a ≠ ⊤ := by
  change (r7NormalizedFullTaggedTargetMeasure L beta (r7TaggedSelectedRootHead T n))⁻¹ *
      (r7TaggedSelectedRootHead T n).indicator (D L beta) a ≠ ⊤
  apply ENNReal.mul_ne_top
  · exact ENNReal.inv_ne_top.mpr (ne_of_gt (taggedHead_mass_pos_of_rawHead_pos L beta T n h))
  by_cases ha : a ∈ r7TaggedSelectedRootHead T n
  · rw [Set.indicator_of_mem ha]
    exact D_ne_top L beta a
  · rw [Set.indicator_of_notMem ha]
    exact ENNReal.zero_ne_top

end
end VPSP.R7TaggedDensityFiniteness20260923

#print axioms VPSP.R7TaggedDensityFiniteness20260923.r7TargetSquareDensity_ne_top
#print axioms VPSP.R7TaggedDensityFiniteness20260923.D_ne_top
#print axioms VPSP.R7TaggedDensityFiniteness20260923.taggedHead_mass_pos_of_rawHead_pos
#print axioms VPSP.R7TaggedDensityFiniteness20260923.Q_ne_top
