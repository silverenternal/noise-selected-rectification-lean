import Research.NoiseSelectedRectification.R7NormalizedThreePieceTaggedSquareTransport20260923
import Research.NoiseSelectedRectification.R7TargetTaggedSquareBranchMass20260923

/-!
# R7 normalized tagged-annulus mass exhaustion

This atom scales the certified raw finite tagged-square annulus masses by the
already verified global physical normalizer.  It proves convergence of those
*mass numbers* for a fixed Borel normal window.  It makes no claim about an
unbounded tagged-coordinate measure identity, a posterior coordinate law, or
total variation.
-/
namespace VPSP.R7NormalizedTaggedAnnulusMass20260923

open Filter MeasureTheory Set
open scoped Topology
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7NormalizedFiniteWindowTransport20260923
open VPSP.R7NormalizedThreePieceTaggedSquareTransport20260923
open VPSP.R7PhysicalRawThreePieceReassembly20260923
open VPSP.R7PhysicalRawSquareBranchInterchange20260923
open VPSP.R7TargetTaggedSquareBranchMass20260923
open VPSP.R7TargetSquareAnnulusExhaustion20260923
open VPSP.R7TargetBindDensityBridge20260923
open VPSP.R7SkewBindConditionalTransport20260923
open VPSP.R7FiniteTargetTaggedSquareBranches20260923
open VPSP.R7FiniteJointWeightedTaggedSquareTransport20260923
noncomputable section

/-- Scaling the two raw tagged-branch masses by the verified normalizer gives
exactly the mass of the normalized finite three-piece physical transport. -/
theorem normalizedThreePiece_taggedBranch_mass_eq_normalizerInv_mul
    (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (Measure.map squareSignJointMap
      (Measure.map (r7NormalSkewMap L beta)
        ((scalarPhysicalPosteriorMeasure L beta).restrict
          (r7SourceThreePieceSquarePreimage L beta J a b))) Set.univ) =
      r7PhysicalNormalizerInv L beta *
        ((Measure.map tagPosJointMap
          (r7TargetSquareCoordinateBranch L beta J a b) Set.univ) +
          (Measure.map tagNegJointMap
            (r7TargetSquareCoordinateBranch L beta J a b) Set.univ)) := by
  rw [map_squareSignJointMap_map_r7NormalizedThreePieceSquarePreimage_eq_normalizerInv_smul_twoTaggedBranches
    L beta J hJ a b ha hab]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.add_apply,
    Measure.map_apply measurable_tagPosJointMap MeasurableSet.univ,
    Measure.map_apply measurable_tagNegJointMap MeasurableSet.univ,
    Set.preimage_univ]

/-- For a fixed Borel normal window, the masses of the normalized physical
finite three-piece transports through the two tagged nonzero square branches
converge to the normalizer-scaled finite-window target mass. -/
theorem tendsto_normalizedThreePiece_taggedAnnulus_mass
    (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J) :
    Tendsto
      (fun n : ℕ =>
        (Measure.map squareSignJointMap
          (Measure.map (r7NormalSkewMap L beta)
            ((scalarPhysicalPosteriorMeasure L beta).restrict
              (r7SourceThreePieceSquarePreimage L beta J
                (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)))) Set.univ))
      atTop
      (𝓝 (r7PhysicalNormalizerInv L beta * (r7TargetJointMeasure L beta J) Set.univ)) := by
  have hraw := tendsto_taggedSquareBranch_mass L beta J hJ
  change Tendsto
      (fun n : ℕ =>
        (Measure.map tagPosJointMap
          (r7TargetSquareCoordinateBranch L beta J
            (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) Set.univ) +
          (Measure.map tagNegJointMap
            (r7TargetSquareCoordinateBranch L beta J
              (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) Set.univ))
      atTop (𝓝 ((r7TargetJointMeasure L beta J) Set.univ)) at hraw
  have hscaled : Tendsto
      (fun n : ℕ => r7PhysicalNormalizerInv L beta *
        ((Measure.map tagPosJointMap
          (r7TargetSquareCoordinateBranch L beta J
            (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) Set.univ) +
          (Measure.map tagNegJointMap
            (r7TargetSquareCoordinateBranch L beta J
              (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) Set.univ)))
      atTop
      (𝓝 (r7PhysicalNormalizerInv L beta * (r7TargetJointMeasure L beta J) Set.univ)) := by
    simpa [Function.comp_def] using
      ((ENNReal.continuous_const_mul (r7PhysicalNormalizerInv_ne_top L beta)).tendsto
        ((r7TargetJointMeasure L beta J) Set.univ)).comp hraw
  apply (tendsto_congr' (Eventually.of_forall fun n => ?_)).mpr hscaled
  exact normalizedThreePiece_taggedBranch_mass_eq_normalizerInv_mul L beta J hJ
    (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) (by positivity) (by
      have hn : (0 : ℝ) ≤ n := by exact_mod_cast Nat.zero_le n
      have h : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
      calc
        1 / ((n : ℝ) + 1) ≤ 1 := by simpa [one_div] using inv_le_one_of_one_le₀ h
        _ ≤ (n : ℝ) + 1 := h)

end
end VPSP.R7NormalizedTaggedAnnulusMass20260923

#print axioms VPSP.R7NormalizedTaggedAnnulusMass20260923.normalizedThreePiece_taggedBranch_mass_eq_normalizerInv_mul
#print axioms VPSP.R7NormalizedTaggedAnnulusMass20260923.tendsto_normalizedThreePiece_taggedAnnulus_mass
