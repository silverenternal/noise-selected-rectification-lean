import Research.NoiseSelectedRectification.R7TaggedDensityFiniteness20260923
import Research.NoiseSelectedRectification.R7TaggedComplementMassTransport20260923
import Research.NoiseSelectedRectification.R7PhysicalPosteriorCoordinateTVBridge20260923
namespace Test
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
private lemma measQ (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) : Measurable (Q L beta T n) := by
 unfold Q
 exact ((measD L beta).indicator (measurableSet_r7TaggedSelectedRootHead T n)).const_smul _
private lemma Dtop (L beta:ℝ) : ∀ᵐ a ∂r7TaggedTargetReference, D L beta a < ⊤ :=
 Filter.Eventually.of_forall fun a => lt_top_iff_ne_top.mpr (D_ne_top L beta a)
private lemma Qtop (L beta:ℝ)(T:ℕ→ℝ)(n:ℕ)(h:0<r7SelectedRootPhysicalRawHeadMass L beta T n) : ∀ᵐ a ∂r7TaggedTargetReference, Q L beta T n a < ⊤ :=
 Filter.Eventually.of_forall fun a => lt_top_iff_ne_top.mpr (Q_ne_top L beta T n h a)
lemma intD (L beta:ℝ) : (∫ a, (D L beta a).toReal ∂r7TaggedTargetReference) = 1 := by
 rw [integral_toReal (measD L beta).aemeasurable (Dtop L beta)]
 rw [← setLIntegral_univ, ← withDensity_apply (D L beta) MeasurableSet.univ, ← full L beta, r7NormalizedFullTaggedTargetMeasure_univ]
 norm_num
lemma intQ (L beta:ℝ)(T:ℕ→ℝ)(n:ℕ)(h:0<r7SelectedRootPhysicalRawHeadMass L beta T n) : (∫ a, (Q L beta T n a).toReal ∂r7TaggedTargetReference) = 1 := by
 rw [integral_toReal (measQ L beta T n).aemeasurable (Qtop L beta T n h)]
 rw [← setLIntegral_univ, ← withDensity_apply (Q L beta T n) MeasurableSet.univ, ← cand L beta T n h]
 rw [Measure.map_apply (measurable_r7PhysicalToTaggedMap L beta) MeasurableSet.univ]
 simp only [Set.preimage_univ]
 rw [r7SelectedRootPhysicalCandidateMeasure_univ L beta T n h]
 norm_num
lemma intDfinite (L beta : ℝ) : Integrable (fun a => (D L beta a).toReal) r7TaggedTargetReference := by
 apply integrable_toReal_of_lintegral_ne_top (measD L beta).aemeasurable
 rw [← setLIntegral_univ, ← withDensity_apply (D L beta) MeasurableSet.univ, ← full L beta, r7NormalizedFullTaggedTargetMeasure_univ]
 norm_num
lemma intQfinite (L beta : ℝ)(T:ℕ→ℝ)(n:ℕ)(h:0<r7SelectedRootPhysicalRawHeadMass L beta T n) : Integrable (fun a => (Q L beta T n a).toReal) r7TaggedTargetReference := by
 apply integrable_toReal_of_lintegral_ne_top (measQ L beta T n).aemeasurable
 rw [← setLIntegral_univ, ← withDensity_apply (Q L beta T n) MeasurableSet.univ, ← cand L beta T n h]
 rw [Measure.map_apply (measurable_r7PhysicalToTaggedMap L beta) MeasurableSet.univ]
 simp only [Set.preimage_univ]
 rw [r7SelectedRootPhysicalCandidateMeasure_univ L beta T n h]
 norm_num
lemma intDcompl (L beta:ℝ)(T:ℕ→ℝ)(n:ℕ) :
 (∫ a in (r7TaggedSelectedRootHead T n)ᶜ, (D L beta a).toReal ∂r7TaggedTargetReference) =
 (scalarPhysicalPosteriorMeasure L beta (r7SelectedRootPhysicalHead T n)ᶜ).toReal := by
 rw [integral_toReal ((measD L beta).aemeasurable.restrict) (ae_restrict_of_ae (Dtop L beta))]
 rw [← withDensity_apply (D L beta) (measurableSet_r7TaggedSelectedRootHead T n).compl, ← full L beta]
 exact congrArg ENNReal.toReal
  (normalizedFullTaggedTarget_taggedHead_compl_eq_physicalPosterior_head_compl L beta T n)
lemma intDhead (L beta:ℝ)(T:ℕ→ℝ)(n:ℕ) :
 (∫ a in r7TaggedSelectedRootHead T n, (D L beta a).toReal ∂r7TaggedTargetReference) =
 (r7NormalizedFullTaggedTargetMeasure L beta (r7TaggedSelectedRootHead T n)).toReal := by
 rw [integral_toReal ((measD L beta).aemeasurable.restrict) (ae_restrict_of_ae (Dtop L beta))]
 rw [← withDensity_apply (D L beta) (measurableSet_r7TaggedSelectedRootHead T n), ← full L beta]
lemma mpos (L beta:ℝ)(T:ℕ→ℝ)(n:ℕ)(h:0<r7SelectedRootPhysicalRawHeadMass L beta T n) :
 0 < (r7NormalizedFullTaggedTargetMeasure L beta (r7TaggedSelectedRootHead T n)).toReal := by
 apply ENNReal.toReal_pos (ne_of_gt (taggedHead_mass_pos_of_rawHead_pos L beta T n h))
 have hfin : r7NormalizedFullTaggedTargetMeasure L beta (r7TaggedSelectedRootHead T n) < ⊤ :=
   lt_of_le_of_lt (measure_mono (subset_univ _)) (by rw [r7NormalizedFullTaggedTargetMeasure_univ L beta]; norm_num)
 exact ne_of_lt hfin
lemma mle (L beta:ℝ)(T:ℕ→ℝ)(n:ℕ) :
 (r7NormalizedFullTaggedTargetMeasure L beta (r7TaggedSelectedRootHead T n)).toReal ≤ 1 := by
 calc
  (r7NormalizedFullTaggedTargetMeasure L beta (r7TaggedSelectedRootHead T n)).toReal ≤
    (r7NormalizedFullTaggedTargetMeasure L beta Set.univ).toReal :=
      ENNReal.toReal_mono (by rw [r7NormalizedFullTaggedTargetMeasure_univ L beta]; norm_num)
        (measure_mono (subset_univ _))
  _ = 1 := by rw [r7NormalizedFullTaggedTargetMeasure_univ L beta]; norm_num
lemma qreal_head (L beta:ℝ)(T:ℕ→ℝ)(n:ℕ)(h:0<r7SelectedRootPhysicalRawHeadMass L beta T n)
 {a} (ha:a ∈ r7TaggedSelectedRootHead T n) :
 (Q L beta T n a).toReal = (D L beta a).toReal /
   (r7NormalizedFullTaggedTargetMeasure L beta (r7TaggedSelectedRootHead T n)).toReal := by
 unfold Q
 change (((r7NormalizedFullTaggedTargetMeasure L beta (r7TaggedSelectedRootHead T n))⁻¹ *
      (r7TaggedSelectedRootHead T n).indicator (D L beta) a)).toReal = _
 rw [Set.indicator_of_mem ha, ENNReal.toReal_mul, ENNReal.toReal_inv]
 ring
lemma qreal_compl (L beta:ℝ)(T:ℕ→ℝ)(n:ℕ){a} (ha:a ∉ r7TaggedSelectedRootHead T n) :
 (Q L beta T n a).toReal = 0 := by simp [Q, ha]
lemma norm_head (L beta:ℝ)(T:ℕ→ℝ)(n:ℕ)(h:0<r7SelectedRootPhysicalRawHeadMass L beta T n)
 {a} (ha:a ∈ r7TaggedSelectedRootHead T n) :
 ‖(D L beta a).toReal - (Q L beta T n a).toReal‖ =
 (D L beta a).toReal * (1 / (r7NormalizedFullTaggedTargetMeasure L beta (r7TaggedSelectedRootHead T n)).toReal - 1) := by
 rw [qreal_head L beta T n h ha]
 have hc : 0 ≤ (D L beta a).toReal *
   (1 / (r7NormalizedFullTaggedTargetMeasure L beta (r7TaggedSelectedRootHead T n)).toReal - 1) :=
   mul_nonneg ENNReal.toReal_nonneg (by
     have hinv := one_le_one_div (mpos L beta T n h) (mle L beta T n)
     linarith)
 have heq : (D L beta a).toReal - (D L beta a).toReal /
   (r7NormalizedFullTaggedTargetMeasure L beta (r7TaggedSelectedRootHead T n)).toReal =
   -((D L beta a).toReal * (1 / (r7NormalizedFullTaggedTargetMeasure L beta (r7TaggedSelectedRootHead T n)).toReal - 1)) := by
   ring
 rw [heq, norm_neg, Real.norm_eq_abs, abs_of_nonneg hc]
lemma norm_compl (L beta:ℝ)(T:ℕ→ℝ)(n:ℕ){a} (ha:a ∉ r7TaggedSelectedRootHead T n) :
 ‖(D L beta a).toReal - (Q L beta T n a).toReal‖ = (D L beta a).toReal := by
 rw [qreal_compl L beta T n ha, sub_zero, Real.norm_eq_abs, abs_of_nonneg]
 exact ENNReal.toReal_nonneg
lemma l1 (L beta:ℝ)(T:ℕ→ℝ)(n:ℕ)(h:0<r7SelectedRootPhysicalRawHeadMass L beta T n) :
 (∫ a, ‖(D L beta a).toReal - (Q L beta T n a).toReal‖ ∂r7TaggedTargetReference) =
 2 * (scalarPhysicalPosteriorMeasure L beta (r7SelectedRootPhysicalHead T n)ᶜ).toReal := by
 have hi := (intDfinite L beta).sub (intQfinite L beta T n h) |>.norm
 change (∫ a, ‖((fun a => (D L beta a).toReal) - (fun a => (Q L beta T n a).toReal)) a‖ ∂r7TaggedTargetReference) = _
 rw [← integral_add_compl (measurableSet_r7TaggedSelectedRootHead T n) hi]
 simp only [Pi.sub_apply]
 rw [show (∫ (a : (ℝ × ℝ) × ℝ) in r7TaggedSelectedRootHead T n, ‖(D L beta a).toReal - (Q L beta T n a).toReal‖ ∂r7TaggedTargetReference) =
   ∫ a in r7TaggedSelectedRootHead T n, (D L beta a).toReal * (1 / (r7NormalizedFullTaggedTargetMeasure L beta (r7TaggedSelectedRootHead T n)).toReal - 1) ∂r7TaggedTargetReference by
   apply integral_congr_ae
   filter_upwards [ae_restrict_mem (μ := r7TaggedTargetReference) (measurableSet_r7TaggedSelectedRootHead T n)] with a ha
   exact norm_head L beta T n h ha]
 rw [show (∫ (a : (ℝ × ℝ) × ℝ) in (r7TaggedSelectedRootHead T n)ᶜ, ‖(D L beta a).toReal - (Q L beta T n a).toReal‖ ∂r7TaggedTargetReference) =
   ∫ a in (r7TaggedSelectedRootHead T n)ᶜ, (D L beta a).toReal ∂r7TaggedTargetReference by
   apply integral_congr_ae
   filter_upwards [ae_restrict_mem (μ := r7TaggedTargetReference) (measurableSet_r7TaggedSelectedRootHead T n).compl] with a ha
   exact norm_compl L beta T n ha]
 rw [integral_mul_const, intDhead, intDcompl]
 have hsplit := integral_add_compl (measurableSet_r7TaggedSelectedRootHead T n) (intDfinite L beta)
 rw [intDhead, intDcompl, intD L beta] at hsplit
 have hp := mpos L beta T n h
 field_simp [ne_of_gt hp]
 linarith
theorem tv (L beta:ℝ)(T:ℕ→ℝ)(n:ℕ)(h:0<r7SelectedRootPhysicalRawHeadMass L beta T n) :
 VPSP.R7PhysicalPosteriorCoordinateTVBridge20260923.physicalDensityTV r7TaggedTargetReference
   (fun a => (D L beta a).toReal) (fun a => (Q L beta T n a).toReal) =
 (scalarPhysicalPosteriorMeasure L beta (r7SelectedRootPhysicalHead T n)ᶜ).toReal := by
 unfold VPSP.R7PhysicalPosteriorCoordinateTVBridge20260923.physicalDensityTV
 rw [l1 L beta T n h]
 ring
theorem tvtendsto (T:ℕ→ℝ)(hT:∀ n,0≤T n)(hroot:∀ n:ℕ,
 VPSP.R7LogTailScalarPhaseRootAtoms.scalarLogTailPhase 1 (n:ℝ) ((1:ℝ)/2) (T n)=0) :
 Tendsto (fun n:ℕ => VPSP.R7PhysicalPosteriorCoordinateTVBridge20260923.physicalDensityTV r7TaggedTargetReference
  (fun a => (D (n+1:ℕ) ((1:ℝ)/2) a).toReal) (fun a => (Q (n+1:ℕ) ((1:ℝ)/2) T (n+1) a).toReal)) atTop (nhds 0) := by
 have htail := VPSP.R7SelectedRootPhysicalPosteriorTailEndpoint20260923.tendsto_scalarPhysicalPosteriorMeasure_selectedRootHead_compl_toReal_zero T hT hroot
 have hcomp := htail.comp (tendsto_add_atTop_nat 1)
 convert hcomp using 1
 funext n
 have hp := VPSP.R7SelectedRootCriticalPositivity20260923.critical_root_raw_head_mass_pos_succ
  ((n+1:ℕ):ℝ) ((1:ℝ)/2) T hT hroot n
 rw [tv ((n+1:ℕ):ℝ) ((1:ℝ)/2) T (n+1) hp]
 rfl
end
end Test
