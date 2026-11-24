import Research.NoiseSelectedRectification.R7PhysicalStrictTailFubiniAtom20260923
import Research.NoiseSelectedRectification.R7PhysicalEquation49TwoBranchAtom20260923

/-!
# R7 literal target-fibre evaluation

For each literal normal-coordinate fibre, the ENNReal target-density integral
is identified with the already proved Gaussian fibre normalizer.  This uses
the unconditional finite weighted normal-scale pushforward at the actual
unbounded target window `univ`; it introduces no new hypothesis or Fubini
interchange.
-/
namespace VPSP.R7PhysicalTargetFibreEvaluation20260923

open MeasureTheory Set
open scoped ENNReal
open VPSP.R7FiniteNormalScaleMap20260923
open VPSP.R7LiteralWeightedNormalFibreMap20260923
open VPSP.R7SkewBindConditionalTransport20260923
open VPSP.R7LogTailScalarGaussianNormalizer
open VPSP.R7LogTailScalarPhaseFactorization
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7PhysicalStrictTailFubiniAtom20260923
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7SelectedRootPhysicalOmittedTailSet20260923
open VPSP.R7PhysicalEquation49TwoBranchAtom20260923
noncomputable section

/-- The literal rescaled target fibre has the same total mass as its source
fibre.  The equality is at the ENNReal density-integral level and applies to
the unbounded full normal-coordinate fibre. -/
theorem lintegral_r7TargetDensity_univ_eq_sourceFibre
    (L beta x : ℝ) :
    ∫⁻ u : ℝ, r7TargetDensity
      L beta Set.univ x u =
      ENNReal.ofReal (∫ y : ℝ,
        literalFibreWeight (scalarPolynomialPhaseCoefficient beta x)
          (Real.exp (-L)) y) := by
  let a : ℝ := scalarPolynomialPhaseCoefficient beta x
  let eps : ℝ := Real.exp (-L)
  have hmap := map_literalFibre_normalScale_eq_target a eps Set.univ
    (by
      dsimp [a, scalarPolynomialPhaseCoefficient]
      positivity)
    (Real.exp_pos _) MeasurableSet.univ
  have hmass := congrArg (fun m : Measure ℝ => m Set.univ) hmap
  rw [Measure.map_apply (measurable_normalScaleMap a eps) MeasurableSet.univ] at hmass
  have hpre : normalScaleMap a eps ⁻¹' (Set.univ : Set ℝ) = Set.univ := by simp
  rw [weightedSource, hpre, Measure.restrict_univ] at hmass
  rw [withDensity_apply _ MeasurableSet.univ] at hmass
  rw [setLIntegral_univ] at hmass
  rw [weightedTarget, Measure.restrict_univ, withDensity_apply _ MeasurableSet.univ] at hmass
  rw [setLIntegral_univ] at hmass
  have htarget :
      (∫⁻ u : ℝ, ENNReal.ofReal ((eps / a) * literalFibreWeight a eps ((eps / a) * u))) =
        ∫⁻ y : ℝ, ENNReal.ofReal (literalFibreWeight a eps y) := hmass.symm
  change (∫⁻ u : ℝ, r7TargetDensity
    L beta Set.univ x u) = _
  unfold r7TargetDensity
  simp only [Set.indicator_univ]
  exact htarget.trans (MeasureTheory.ofReal_integral_eq_lintegral_ofReal
    (literalFibreWeight_integrable a eps)
    (Filter.Eventually.of_forall (literalFibreWeight_nonneg a eps))).symm

/-- Evaluating the source fibre turns the literal target-density integral into
its negative-phase soft cutoff. -/
theorem lintegral_r7TargetDensity_univ_eq_negativePhaseSoftCutoff
    (L beta x : ℝ) :
    ∫⁻ u : ℝ, r7TargetDensity
      L beta Set.univ x u =
      ENNReal.ofReal ((1 + Real.exp (- scalarLogTailPhase L beta x)) ^ (-((1 : ℝ) / 2))) := by
  rw [lintegral_r7TargetDensity_univ_eq_sourceFibre]
  change ENNReal.ofReal (∫ y : ℝ,
    scalarStandardGaussianDensity y * scalarLogTailFibreLikelihood
      (scalarPolynomialPhaseCoefficient beta x) (Real.exp (-L)) y) = _
  rw [scalarGaussianFibreNormalizer_eq_negativePhaseSoftCutoff]

/-- After including the outer standard Gaussian density, the literal target
joint-density fibre is exactly the positive equation-(49) soft-cutoff factor.
This is still a pointwise fibre calculation, prior to the outer tail Fubini
and two-branch square-coordinate COV. -/
theorem lintegral_r7TargetJointDensity_univ_eq_equation49_fibreFactor
    (L beta x : ℝ) :
    ∫⁻ u : ℝ, VPSP.R7TargetBindDensityBridge20260923.r7TargetJointDensity
      L beta Set.univ (x, u) =
      ENNReal.ofReal (Real.exp (-L) / Real.sqrt (2 * Real.pi) *
        (1 + x ^ 2) ^ (-beta) *
          VPSP.R7LogTailScalarEquation49Normalizer.scalarEquation49SoftCutoff
            (scalarLogTailPhase L beta x)) := by
  have hmeas : Measurable (r7TargetDensity L beta Set.univ x) := by
    unfold r7TargetDensity
    simp only [Set.indicator_univ]
    unfold literalFibreWeight scalarStandardGaussianDensity scalarLogTailFibreLikelihood
      scalarPolynomialPhaseCoefficient
    fun_prop
  unfold VPSP.R7TargetBindDensityBridge20260923.r7TargetJointDensity
  change (∫⁻ u : ℝ, ENNReal.ofReal (scalarStandardGaussianDensity x) *
    r7TargetDensity L beta Set.univ x u) = _
  rw [lintegral_const_mul _ hmeas]
  rw [lintegral_r7TargetDensity_univ_eq_negativePhaseSoftCutoff]
  have hgauss : 0 ≤ scalarStandardGaussianDensity x := by
    unfold scalarStandardGaussianDensity
    positivity
  rw [← ENNReal.ofReal_mul hgauss]
  have hreal := scalarGaussianDensity_mul_phaseFactoredFibre_eq L beta x
  rw [scalarGaussianFibreNormalizer_eq_negativePhaseSoftCutoff] at hreal
  exact congrArg ENNReal.ofReal hreal

/-- The literal strict physical square-tail mass now has its outer `x`
ENNReal integral with the exact equation-(49) fibre factor.  No square COV
has yet been used: the strict tail remains the literal predicate `T n < x^2`.
-/
theorem scalarPhysicalRawMeasure_strictTail_eq_lintegral_equation49_x
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    scalarPhysicalRawMeasure L beta (r7SelectedRootPhysicalTail T n) =
      ∫⁻ x : ℝ,
        if T n < x ^ 2 then
          ENNReal.ofReal (Real.exp (-L) / Real.sqrt (2 * Real.pi) *
            (1 + x ^ 2) ^ (-beta) * scalarEquation49SoftCutoff
              (scalarLogTailPhase L beta x))
        else 0 := by
  rw [scalarPhysicalRawMeasure_strictTail_eq_lintegral_prod]
  apply lintegral_congr
  intro x
  by_cases htail : T n < x ^ 2
  · simp only [htail, ↓reduceIte]
    exact lintegral_r7TargetJointDensity_univ_eq_equation49_fibreFactor L beta x
  · simp only [htail, ↓reduceIte]
    exact lintegral_zero

/-- The final two-sign square-coordinate COV for the literal strict cutoff,
expressed as an exact real integral identity.  Both nonzero inverse branches
are retained.  This is the unbounded COV reassembly needed after converting
the nonnegative outer ENNReal integral to its real integral. -/
theorem twoBranch_prefactored_equation49Kernel_strictTail
    (L beta cutoff : ℝ) :
    (∫ x in Ioi (0 : ℝ),
      (Real.exp (-L) / Real.sqrt (2 * Real.pi)) *
        (if cutoff < x ^ 2 then
          (1 + x ^ 2) ^ (-beta) * scalarEquation49SoftCutoff
            (scalarLogTailPhase L beta (Real.sqrt (x ^ 2))) else 0)) +
      (∫ x in Iio (0 : ℝ),
        (Real.exp (-L) / Real.sqrt (2 * Real.pi)) *
          (if cutoff < x ^ 2 then
            (1 + x ^ 2) ^ (-beta) * scalarEquation49SoftCutoff
              (scalarLogTailPhase L beta (Real.sqrt (x ^ 2))) else 0)) =
      Real.exp (-L) / Real.sqrt (2 * Real.pi) *
        ∫ t in Ioi (0 : ℝ), t ^ (-((1 : ℝ) / 2)) *
          (if cutoff < t then (1 + t) ^ (-beta) * scalarEquation49SoftCutoff
            (scalarLogTailPhase L beta (Real.sqrt t)) else 0) := by
  simpa only [mul_ite, mul_zero] using
    (twoBranch_prefactored_square_eq_equation49_coordinate L
      (fun t => if cutoff < t then (1 + t) ^ (-beta) * scalarEquation49SoftCutoff
        (scalarLogTailPhase L beta (Real.sqrt t)) else 0))

/-- The same two-sign strict-tail COV, now with the phase in the literal
outer-coordinate form used by `scalarPhysicalRawMeasure_strictTail_eq_lintegral_equation49_x`. -/
theorem twoBranch_prefactored_equation49Kernel_strictTail_phase_x
    (L beta cutoff : ℝ) :
    (∫ x in Ioi (0 : ℝ),
      (Real.exp (-L) / Real.sqrt (2 * Real.pi)) *
        (if cutoff < x ^ 2 then
          (1 + x ^ 2) ^ (-beta) * scalarEquation49SoftCutoff
            (scalarLogTailPhase L beta x) else 0)) +
      (∫ x in Iio (0 : ℝ),
        (Real.exp (-L) / Real.sqrt (2 * Real.pi)) *
          (if cutoff < x ^ 2 then
            (1 + x ^ 2) ^ (-beta) * scalarEquation49SoftCutoff
              (scalarLogTailPhase L beta x) else 0)) =
      Real.exp (-L) / Real.sqrt (2 * Real.pi) *
        ∫ t in Ioi (0 : ℝ), t ^ (-((1 : ℝ) / 2)) *
          (if cutoff < t then (1 + t) ^ (-beta) * scalarEquation49SoftCutoff
            (scalarLogTailPhase L beta (Real.sqrt t)) else 0) := by
  have hphase (x : ℝ) : scalarLogTailPhase L beta (Real.sqrt (x ^ 2)) =
      scalarLogTailPhase L beta x := by
    unfold scalarLogTailPhase
    rw [Real.sq_sqrt (sq_nonneg x)]
  rw [show (∫ x in Ioi (0 : ℝ),
      (Real.exp (-L) / Real.sqrt (2 * Real.pi)) *
        (if cutoff < x ^ 2 then (1 + x ^ 2) ^ (-beta) *
          scalarEquation49SoftCutoff (scalarLogTailPhase L beta x) else 0)) =
      ∫ x in Ioi (0 : ℝ),
        (Real.exp (-L) / Real.sqrt (2 * Real.pi)) *
          (if cutoff < x ^ 2 then (1 + x ^ 2) ^ (-beta) *
            scalarEquation49SoftCutoff (scalarLogTailPhase L beta (Real.sqrt (x ^ 2))) else 0) by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [hphase x]]
  rw [show (∫ x in Iio (0 : ℝ),
      (Real.exp (-L) / Real.sqrt (2 * Real.pi)) *
        (if cutoff < x ^ 2 then (1 + x ^ 2) ^ (-beta) *
          scalarEquation49SoftCutoff (scalarLogTailPhase L beta x) else 0)) =
      ∫ x in Iio (0 : ℝ),
        (Real.exp (-L) / Real.sqrt (2 * Real.pi)) *
          (if cutoff < x ^ 2 then (1 + x ^ 2) ^ (-beta) *
            scalarEquation49SoftCutoff (scalarLogTailPhase L beta (Real.sqrt (x ^ 2))) else 0) by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [hphase x]]
  exact twoBranch_prefactored_equation49Kernel_strictTail L beta cutoff

/-- The literal outer strict-tail equation-(49) factor is integrable.  Its
finiteness is inherited from the already established finite raw physical
measure, rather than assumed as an analytic side condition. -/
theorem integrable_equation49StrictTailXIntegrand
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    Integrable (fun x : ℝ =>
      if T n < x ^ 2 then
        Real.exp (-L) / Real.sqrt (2 * Real.pi) * (1 + x ^ 2) ^ (-beta) *
          scalarEquation49SoftCutoff (scalarLogTailPhase L beta x)
      else 0) := by
  let g : ℝ → ℝ := fun x =>
    if T n < x ^ 2 then
      Real.exp (-L) / Real.sqrt (2 * Real.pi) * (1 + x ^ 2) ^ (-beta) *
        scalarEquation49SoftCutoff (scalarLogTailPhase L beta x)
    else 0
  have hmeas : Measurable g := by
    apply Measurable.ite
      (measurableSet_lt measurable_const (measurable_id.pow_const (2 : ℕ)))
    · unfold scalarEquation49SoftCutoff scalarLogTailPhase
      fun_prop
    · fun_prop
  have hnonneg : ∀ x, 0 ≤ g x := by
    intro x
    unfold g
    split_ifs
    · apply mul_nonneg
      · apply mul_nonneg
        · exact div_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _)
        · exact Real.rpow_nonneg (by positivity) _
      · unfold scalarEquation49SoftCutoff
        exact Real.rpow_nonneg (by positivity) _
    · exact le_rfl
  have hmass : (∫⁻ x : ℝ, ENNReal.ofReal (g x)) < ∞ := by
    simp only [g, apply_ite, ENNReal.ofReal_zero]
    rw [← scalarPhysicalRawMeasure_strictTail_eq_lintegral_equation49_x]
    letI : IsFiniteMeasure (scalarPhysicalRawMeasure L beta) :=
      scalarPhysicalRawMeasure_isFinite L beta
    exact measure_lt_top _ _
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  convert hmass using 1
  apply lintegral_congr
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg x)]

/-- Taking `toReal` of the finite literal raw strict-tail mass yields exactly
the ordinary real outer equation-(49) integral. -/
theorem scalarPhysicalRawMeasure_strictTail_toReal_eq_integral_equation49_x
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    (scalarPhysicalRawMeasure L beta (r7SelectedRootPhysicalTail T n)).toReal =
      ∫ x : ℝ,
        if T n < x ^ 2 then
          Real.exp (-L) / Real.sqrt (2 * Real.pi) * (1 + x ^ 2) ^ (-beta) *
            scalarEquation49SoftCutoff (scalarLogTailPhase L beta x)
        else 0 := by
  rw [scalarPhysicalRawMeasure_strictTail_eq_lintegral_equation49_x]
  symm
  have hconv := integral_eq_lintegral_of_nonneg_ae
    (μ := volume)
    (f := fun x : ℝ => if T n < x ^ 2 then
      Real.exp (-L) / Real.sqrt (2 * Real.pi) * (1 + x ^ 2) ^ (-beta) *
        scalarEquation49SoftCutoff (scalarLogTailPhase L beta x) else 0)
    (by
      filter_upwards [] with x
      split_ifs
      · apply mul_nonneg
        · apply mul_nonneg
          · exact div_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _)
          · exact Real.rpow_nonneg (by positivity) _
        · unfold scalarEquation49SoftCutoff
          exact Real.rpow_nonneg (by positivity) _
      · exact le_rfl)
    (integrable_equation49StrictTailXIntegrand L beta T n).aestronglyMeasurable
  simpa only [apply_ite, ENNReal.ofReal_zero] using hconv

/-- The finite real outer strict-tail integral splits into the positive and
negative nonzero square branches; the singleton at zero is null for volume. -/
theorem integral_equation49StrictTailX_eq_Ioi_add_Iio
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    (∫ x : ℝ,
      if T n < x ^ 2 then
        Real.exp (-L) / Real.sqrt (2 * Real.pi) * (1 + x ^ 2) ^ (-beta) *
          scalarEquation49SoftCutoff (scalarLogTailPhase L beta x)
      else 0) =
      (∫ x in Ioi (0 : ℝ),
        if T n < x ^ 2 then
          Real.exp (-L) / Real.sqrt (2 * Real.pi) * (1 + x ^ 2) ^ (-beta) *
            scalarEquation49SoftCutoff (scalarLogTailPhase L beta x)
        else 0) +
      (∫ x in Iio (0 : ℝ),
        if T n < x ^ 2 then
          Real.exp (-L) / Real.sqrt (2 * Real.pi) * (1 + x ^ 2) ^ (-beta) *
            scalarEquation49SoftCutoff (scalarLogTailPhase L beta x)
        else 0) := by
  let g : ℝ → ℝ := fun x =>
    if T n < x ^ 2 then
      Real.exp (-L) / Real.sqrt (2 * Real.pi) * (1 + x ^ 2) ^ (-beta) *
        scalarEquation49SoftCutoff (scalarLogTailPhase L beta x)
    else 0
  have hsplit := integral_add_compl (f := g) (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi
    (integrable_equation49StrictTailXIntegrand L beta T n)
  rw [compl_Ioi, integral_Iic_eq_integral_Iio] at hsplit
  simpa only [g] using hsplit.symm

/-- Exact physical strict-tail / equation-(49) tail bridge.  The raw mass is
finite, so its `toReal` is the literal two-sign square-coordinate tail with
the physical prefactor retained. -/
theorem scalarPhysicalRawMeasure_strictTail_toReal_eq_equation49Tail
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    (scalarPhysicalRawMeasure L beta (r7SelectedRootPhysicalTail T n)).toReal =
      Real.exp (-L) / Real.sqrt (2 * Real.pi) *
        ∫ t in Ioi (0 : ℝ), t ^ (-((1 : ℝ) / 2)) *
          (if T n < t then (1 + t) ^ (-beta) * scalarEquation49SoftCutoff
            (scalarLogTailPhase L beta (Real.sqrt t)) else 0) := by
  have hbranch (s : Set ℝ) :
      (∫ x in s, if T n < x ^ 2 then
        Real.exp (-L) / Real.sqrt (2 * Real.pi) * (1 + x ^ 2) ^ (-beta) *
          scalarEquation49SoftCutoff (scalarLogTailPhase L beta x) else 0) =
      ∫ x in s, (Real.exp (-L) / Real.sqrt (2 * Real.pi)) *
        (if T n < x ^ 2 then (1 + x ^ 2) ^ (-beta) *
          scalarEquation49SoftCutoff (scalarLogTailPhase L beta x) else 0) := by
    apply integral_congr_ae
    filter_upwards [] with x
    split_ifs <;> ring
  calc
    (scalarPhysicalRawMeasure L beta (r7SelectedRootPhysicalTail T n)).toReal =
        ∫ x : ℝ, if T n < x ^ 2 then
          Real.exp (-L) / Real.sqrt (2 * Real.pi) * (1 + x ^ 2) ^ (-beta) *
            scalarEquation49SoftCutoff (scalarLogTailPhase L beta x) else 0 :=
      scalarPhysicalRawMeasure_strictTail_toReal_eq_integral_equation49_x L beta T n
    _ = (∫ x in Ioi (0 : ℝ), if T n < x ^ 2 then
          Real.exp (-L) / Real.sqrt (2 * Real.pi) * (1 + x ^ 2) ^ (-beta) *
            scalarEquation49SoftCutoff (scalarLogTailPhase L beta x) else 0) +
        ∫ x in Iio (0 : ℝ), if T n < x ^ 2 then
          Real.exp (-L) / Real.sqrt (2 * Real.pi) * (1 + x ^ 2) ^ (-beta) *
            scalarEquation49SoftCutoff (scalarLogTailPhase L beta x) else 0 :=
      integral_equation49StrictTailX_eq_Ioi_add_Iio L beta T n
    _ = (∫ x in Ioi (0 : ℝ), (Real.exp (-L) / Real.sqrt (2 * Real.pi)) *
          (if T n < x ^ 2 then (1 + x ^ 2) ^ (-beta) *
            scalarEquation49SoftCutoff (scalarLogTailPhase L beta x) else 0)) +
        ∫ x in Iio (0 : ℝ), (Real.exp (-L) / Real.sqrt (2 * Real.pi)) *
          (if T n < x ^ 2 then (1 + x ^ 2) ^ (-beta) *
            scalarEquation49SoftCutoff (scalarLogTailPhase L beta x) else 0) := by
      rw [hbranch (Ioi 0), hbranch (Iio 0)]
    _ = _ := twoBranch_prefactored_equation49Kernel_strictTail_phase_x L beta (T n)

end
end VPSP.R7PhysicalTargetFibreEvaluation20260923

#print axioms VPSP.R7PhysicalTargetFibreEvaluation20260923.lintegral_r7TargetDensity_univ_eq_sourceFibre
#print axioms VPSP.R7PhysicalTargetFibreEvaluation20260923.lintegral_r7TargetDensity_univ_eq_negativePhaseSoftCutoff
#print axioms VPSP.R7PhysicalTargetFibreEvaluation20260923.lintegral_r7TargetJointDensity_univ_eq_equation49_fibreFactor
#print axioms VPSP.R7PhysicalTargetFibreEvaluation20260923.scalarPhysicalRawMeasure_strictTail_eq_lintegral_equation49_x
#print axioms VPSP.R7PhysicalTargetFibreEvaluation20260923.twoBranch_prefactored_equation49Kernel_strictTail
#print axioms VPSP.R7PhysicalTargetFibreEvaluation20260923.twoBranch_prefactored_equation49Kernel_strictTail_phase_x
#print axioms VPSP.R7PhysicalTargetFibreEvaluation20260923.integrable_equation49StrictTailXIntegrand
#print axioms VPSP.R7PhysicalTargetFibreEvaluation20260923.scalarPhysicalRawMeasure_strictTail_toReal_eq_integral_equation49_x
#print axioms VPSP.R7PhysicalTargetFibreEvaluation20260923.integral_equation49StrictTailX_eq_Ioi_add_Iio
#print axioms VPSP.R7PhysicalTargetFibreEvaluation20260923.scalarPhysicalRawMeasure_strictTail_toReal_eq_equation49Tail
