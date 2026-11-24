import Research.NoiseSelectedRectification.R7PhysicalNormalWindowExhaustion20260923
import Research.NoiseSelectedRectification.R7NormalizedFiniteWindowTransport20260923
import Research.NoiseSelectedRectification.R7TargetSquareAnnulusExhaustion20260923

/-!
# R7 normal-window target-mass limit

The physical normal-coordinate windows `[-n,n]` may vary with `n`.  Their
exact target density measures therefore also vary with `n`; nevertheless,
their total raw masses converge to the total physical raw mass.  After the
already verified global normalization, those masses converge to one.  These
are scalar mass limits only and do not identify a limiting target measure,
pushforward, or TV law.
-/
namespace VPSP.R7NormalWindowTargetMassLimit20260923

open Filter MeasureTheory Set Topology
open scoped ENNReal
open VPSP.R7PhysicalNormalWindowExhaustion20260923
open VPSP.R7NormalizedFiniteWindowTransport20260923
open VPSP.R7TargetSquareAnnulusExhaustion20260923
open VPSP.R7PhysicalNormalizerPhaseBridge20260918
open VPSP.R7PhysicalSourceBindBridge20260923
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7SkewBindConditionalTransport20260923
noncomputable section

/-- The target law associated to the physical normal window of radius `n`.
This definition intentionally retains its changing normal window. -/
abbrev r7TargetNormalWindowNatMeasure (L beta : ℝ) (n : ℕ) : Measure (ℝ × ℝ) :=
  r7TargetJointMeasure L beta (Icc (-(n : ℝ)) n)

lemma measurableSet_r7TargetNormalWindowNat (n : ℕ) :
    MeasurableSet (Icc (-(n : ℝ)) n) :=
  measurableSet_Icc

/-- The exact target density associated to expanding physical normal windows
has total raw mass converging to the physical raw normalizer.  No assertion is
made that these changing-window measures converge as measures. -/
theorem tendsto_r7TargetNormalWindowNatMeasure_mass
    (L beta : ℝ) :
    Tendsto
      (fun n : ℕ => (r7TargetNormalWindowNatMeasure L beta n) Set.univ)
      atTop
      (𝓝 ((scalarPhysicalRawMeasure L beta) Set.univ)) := by
  apply (tendsto_congr' (Filter.Eventually.of_forall fun n => ?_)).mpr
    (tendsto_r7PhysicalRaw_normalWindow_mass L beta)
  change (r7TargetJointMeasure L beta (Icc (-(n : ℝ)) n)) Set.univ =
    ((scalarPhysicalRawMeasure L beta).restrict
      (r7SourceNormalWindow L beta (Icc (-(n : ℝ)) n))) Set.univ
  unfold r7TargetJointMeasure
  rw [← VPSP.R7FiniteTargetTaggedSquareBranches20260923.map_r7RawNormalWindow_eq_targetJointDensity
    L beta (Icc (-(n : ℝ)) n) measurableSet_Icc]
  have hmeas : Measurable (fun p : ℝ × ℝ =>
      (p.1, r7NormalScale L beta p.1 p.2)) :=
    measurable_fst.prodMk (measurable_r7NormalScale L beta)
  rw [Measure.map_apply hmeas MeasurableSet.univ]
  simp only [Set.preimage_univ, Measure.restrict_apply_univ]

/-- The same changing-window target masses converge to the checked density
integral normalizer. -/
theorem tendsto_r7TargetNormalWindowNatMeasure_mass_to_integral_normalizer
    (L beta : ℝ) :
    Tendsto
      (fun n : ℕ => (r7TargetNormalWindowNatMeasure L beta n) Set.univ)
      atTop
      (𝓝 (ENNReal.ofReal (scalarPhysicalIteratedNormalizer L beta))) := by
  apply (tendsto_congr' (Filter.Eventually.of_forall fun n => ?_)).mpr
    (tendsto_r7PhysicalRaw_normalWindow_mass_to_integral_normalizer L beta)
  change (r7TargetJointMeasure L beta (Icc (-(n : ℝ)) n)) Set.univ =
    ((scalarPhysicalRawMeasure L beta).restrict
      (r7SourceNormalWindow L beta (Icc (-(n : ℝ)) n))) Set.univ
  unfold r7TargetJointMeasure
  rw [← VPSP.R7FiniteTargetTaggedSquareBranches20260923.map_r7RawNormalWindow_eq_targetJointDensity
    L beta (Icc (-(n : ℝ)) n) measurableSet_Icc]
  have hmeas : Measurable (fun p : ℝ × ℝ =>
      (p.1, r7NormalScale L beta p.1 p.2)) :=
    measurable_fst.prodMk (measurable_r7NormalScale L beta)
  rw [Measure.map_apply hmeas MeasurableSet.univ]
  simp only [Set.preimage_univ, Measure.restrict_apply_univ]

/-- After the verified global normalization, the total mass of each changing
normal-window target density tends to one.  This is a mass statement, not a
claim of target-measure convergence. -/
theorem tendsto_r7NormalizedTargetNormalWindowNatMeasure_mass
    (L beta : ℝ) :
    Tendsto
      (fun n : ℕ =>
        (r7PhysicalNormalizerInv L beta • r7TargetNormalWindowNatMeasure L beta n)
          Set.univ)
      atTop (𝓝 1) := by
  letI : IsFiniteMeasure (scalarPhysicalPosteriorMeasure L beta) :=
    ⟨by rw [scalarPhysicalPosteriorMeasure_univ]; exact ENNReal.one_lt_top⟩
  have hlim := MeasureTheory.tendsto_measure_iUnion_atTop
    (μ := scalarPhysicalPosteriorMeasure L beta) (monotone_r7NormalWindowNat L beta)
  rw [iUnion_r7NormalWindowNat L beta] at hlim
  change Tendsto (fun n : ℕ =>
    (scalarPhysicalPosteriorMeasure L beta) (r7NormalWindowNat L beta n))
    atTop (𝓝 ((scalarPhysicalPosteriorMeasure L beta) Set.univ)) at hlim
  have hlim' : Tendsto (fun n : ℕ =>
      ((scalarPhysicalPosteriorMeasure L beta).restrict
        (r7NormalWindowNat L beta n)) Set.univ) atTop (𝓝 1) := by
    simpa only [Measure.restrict_apply_univ, scalarPhysicalPosteriorMeasure_univ] using hlim
  apply (tendsto_congr' (Filter.Eventually.of_forall fun n => ?_)).mpr hlim' 
  change (r7PhysicalNormalizerInv L beta •
    r7TargetJointMeasure L beta (Icc (-(n : ℝ)) n)) Set.univ = _
  unfold r7TargetJointMeasure
  rw [← map_r7Normalized_normalWindow_eq_normalizerInv_smul_targetDensity
    L beta (Icc (-(n : ℝ)) n) measurableSet_Icc]
  rw [Measure.map_apply
    (VPSP.R7PhysicalRawSquareBranchInterchange20260923.measurable_r7NormalSkewMap L beta)
    MeasurableSet.univ]
  simp only [Set.preimage_univ, Measure.restrict_apply_univ, r7NormalWindowNat]

end
end VPSP.R7NormalWindowTargetMassLimit20260923

#print axioms VPSP.R7NormalWindowTargetMassLimit20260923.tendsto_r7TargetNormalWindowNatMeasure_mass
#print axioms VPSP.R7NormalWindowTargetMassLimit20260923.tendsto_r7TargetNormalWindowNatMeasure_mass_to_integral_normalizer
#print axioms VPSP.R7NormalWindowTargetMassLimit20260923.tendsto_r7NormalizedTargetNormalWindowNatMeasure_mass
