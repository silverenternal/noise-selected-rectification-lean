import Research.NoiseSelectedRectification.R7CriticalLogTailEndpointComposition20260923

/-!
# R7 physical-posterior / coordinate-tail TV bridge interface

The critical-tail file proves decay of an *unnormalized scalar-coordinate*
integral.  A physical posterior total-variation statement needs one further,
measure-level identification: the physical density discrepancy, after its
normalizer, must be the transported coordinate tail.  This module proves the
algebraic last step and keeps that identification as an explicit premise.

No theorem here identifies an R7 posterior, a coordinate map, or a candidate
law.  In particular, a change of variables at the level of sets or integrals
without its Jacobian/Radon--Nikodym identity is insufficient for the premise
below.
-/

namespace VPSP.R7PhysicalPosteriorCoordinateTVBridge20260923

open Filter MeasureTheory Set Topology
open VPSP.R7CriticalLogTailEndpointComposition20260923

noncomputable section

/-- Half the `L¹` distance between two real densities with respect to the
specified physical reference measure.  This is the standard density form of
TV only once the two densities have been proved to define probability laws. -/
def physicalDensityTV {X : Type*} [MeasurableSpace X]
    (mu : Measure X) (p q : X → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x, ‖p x - q x‖ ∂mu

/-- The exact final bridge from a physical density TV discrepancy to the
critical scalar post-root tail.

`hcoordinate_l1` is the unresolved mathematical datum for R7: it says that
*the actual physical L¹ discrepancy* is exactly twice the coordinate-tail
integral divided by the actual physical normalizer.  Given it, positivity of
the normalizer and the scalar tail makes the desired domination a checked
algebraic consequence. -/
theorem physicalDensityTV_le_criticalPostRootTail_of_coordinate_l1
    {X : Type*} [MeasurableSpace X]
    (mu : Measure X) (p q : ℕ → X → ℝ) (T : ℕ → ℝ)
    (normalizer : ℕ → ℝ)
    (hnormalizer_one : ∀ n, 1 ≤ normalizer n)
    (hcoordinate_l1 : ∀ n,
      (∫ x, ‖p n x - q n x‖ ∂mu) =
        2 * (criticalPostRootTailMass n T / normalizer n))
    (htail_nonneg : ∀ n, 0 ≤ criticalPostRootTailMass n T) :
    ∀ n, physicalDensityTV mu (p n) (q n) ≤ criticalPostRootTailMass n T := by
  intro n
  rw [physicalDensityTV, hcoordinate_l1 n]
  have hnormalizer_pos : 0 < normalizer n := by linarith [hnormalizer_one n]
  have hdiv_le : criticalPostRootTailMass n T / normalizer n ≤
      criticalPostRootTailMass n T := by
    rw [div_le_iff₀ hnormalizer_pos]
    nlinarith [htail_nonneg n, hnormalizer_one n]
  nlinarith

/-- If a physical posterior/candidate pair is known to be probability
 densities and its exact coordinate L¹ transport is supplied, the preceding
bridge can be passed directly to the scalar R7 endpoint.  Probability status
is intentionally left to the caller: `physicalDensityTV` itself is merely the
density expression. -/
theorem tendsto_physicalDensityTV_zero_of_coordinate_l1
    {X : Type*} [MeasurableSpace X]
    (mu : Measure X) (p q : ℕ → X → ℝ) (T : ℕ → ℝ)
    (normalizer : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      VPSP.R7LogTailScalarPhaseRootAtoms.scalarLogTailPhase
        1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0)
    (hnormalizer_one : ∀ n, 1 ≤ normalizer n)
    (hcoordinate_l1 : ∀ n,
      (∫ x, ‖p n x - q n x‖ ∂mu) =
        2 * (criticalPostRootTailMass n T / normalizer n))
    (htail_nonneg : ∀ n, 0 ≤ criticalPostRootTailMass n T) :
    Tendsto (fun n => physicalDensityTV mu (p n) (q n)) atTop (𝓝 0) := by
  apply tendsto_totalVariation_zero_of_le_criticalPostRootTail T hT_nonneg hroot
  · intro n
    unfold physicalDensityTV
    exact mul_nonneg (by norm_num) (integral_nonneg fun x => norm_nonneg _)
  · exact physicalDensityTV_le_criticalPostRootTail_of_coordinate_l1
      mu p q T normalizer hnormalizer_one hcoordinate_l1 htail_nonneg

end
end VPSP.R7PhysicalPosteriorCoordinateTVBridge20260923

#print axioms VPSP.R7PhysicalPosteriorCoordinateTVBridge20260923.physicalDensityTV_le_criticalPostRootTail_of_coordinate_l1
#print axioms VPSP.R7PhysicalPosteriorCoordinateTVBridge20260923.tendsto_physicalDensityTV_zero_of_coordinate_l1
