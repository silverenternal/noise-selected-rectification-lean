import Mathlib
import Research.NoiseSelectedRectification.R7ConventionalEscapeSetwiseTV20260924
import Research.NoiseSelectedRectification.R7FullEscapeQLInterface20260924
import Research.NoiseSelectedRectification.R7CriticalSourceQLAnalysis20260924

/-!
# R7 conventional uniform escape target middleware

This module names the exact fair-sign/uniform-interval target on the same
`Bool × ℝ` positive escape reference as the literal full-posterior density.
It also certifies both the target density and the flattened full-posterior
density as probability densities.  No asymptotic convergence is asserted.
-/

namespace VPSP.R7UniformEscapeTargetMiddleware20260924

open Filter MeasureTheory Set Topology
open scoped ENNReal
open VPSP.R4ConventionalSetwiseTVBridge20260924
open VPSP.R7ConventionalEscapeCoordinateReference20260924
open VPSP.R7GlobalLogEscapeCOV20260924
open VPSP.R7FullPosteriorEscapeReferenceDensity20260924
open VPSP.R7PhysicalEscapeProbabilityCertificates20260924
open VPSP.R7CriticalFullPosteriorEscapeDensity20260924
open VPSP.R7FullEscapeQLInterface20260924
open VPSP.R7AEInverseFactor20260924
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7SelectedRootTaggedCandidateDensity20260923
open VPSP.R7NormalizedFiniteWindowTransport20260923
open VPSP.R7FixedReferenceSignedVariationBridge20260924
open VPSP.R7PhysicalPosteriorCoordinateTVBridge20260923
open VPSP.R7ConventionalEscapeSetwiseTV20260924
open VPSP.R7CriticalSourceQLAnalysis20260924

noncomputable section

/-- The conventional manuscript target: fair counting sign and uniform
Lebesgue density on the unit escape interval.  Since the ambient reference
already restricts to `r > 0`, the left endpoint convention is immaterial. -/
def uniformEscapeTargetDensity (z : EscapeSign × ℝ) : ℝ :=
  if z.2 ∈ Ioc (0 : ℝ) 1 then (1 : ℝ) / 2 else 0

lemma measurable_uniformEscapeTargetDensity : Measurable uniformEscapeTargetDensity := by
  unfold uniformEscapeTargetDensity
  exact Measurable.ite (measurableSet_Ioc.preimage measurable_snd)
    measurable_const measurable_const

lemma uniformEscapeTargetDensity_nonneg (z : EscapeSign × ℝ) :
    0 ≤ uniformEscapeTargetDensity z := by
  unfold uniformEscapeTargetDensity
  split_ifs <;> norm_num

lemma integrable_uniformEscapeTargetDensity :
    Integrable uniformEscapeTargetDensity escapePositiveReference := by
  let S : Set (EscapeSign × ℝ) := Set.univ ×ˢ Ioc (0 : ℝ) 1
  have hS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Ioc
  have hmass : escapePositiveReference S = 2 := by
    unfold escapePositiveReference escapeReference
    rw [Measure.restrict_apply hS]
    have hinter : S ∩ ((Set.univ : Set EscapeSign) ×ˢ Ioi (0 : ℝ)) = S := by
      ext z
      simp only [S, mem_inter_iff, mem_prod, mem_univ, true_and, mem_Ioc, mem_Ioi]
      constructor
      · exact fun h => h.1
      · intro h
        exact ⟨h, h.1⟩
    rw [hinter]
    rw [Measure.prod_apply hS]
    have hbool : ({false, true} : Set Bool).encard = 2 := by
      rw [show ({false, true} : Set Bool) = Set.univ by ext b; cases b <;> simp,
        Set.encard_univ]
      norm_num
    norm_num [S, Measure.count_apply, Real.volume_Ioc, hbool]
  have hfin : escapePositiveReference S ≠ ∞ := by rw [hmass]; norm_num
  have hfun : uniformEscapeTargetDensity = S.indicator (fun _ => (1 : ℝ) / 2) := by
    funext z
    simp only [uniformEscapeTargetDensity, S]
    by_cases hz : z.2 ∈ Ioc (0 : ℝ) 1 <;> simp [Set.indicator, hz]
  rw [hfun]
  exact (integrable_indicator_iff hS).2
    (integrableOn_const (C := (1 : ℝ) / 2) hfin (by norm_num))

lemma integral_uniformEscapeTargetDensity_eq_one :
    (∫ z, uniformEscapeTargetDensity z ∂escapePositiveReference) = 1 := by
  have href : escapePositiveReference =
      (Measure.count.restrict (Set.univ : Set EscapeSign)).prod
        (volume.restrict (Ioi (0 : ℝ))) := by
    unfold escapePositiveReference escapeReference
    rw [Measure.prod_restrict]
  rw [href]
  rw [integral_prod _ (by simpa only [href] using integrable_uniformEscapeTargetDensity)]
  · simp only [uniformEscapeTargetDensity, mem_Ioc]
    have hi : (∫ y : ℝ in Ioi 0, if 0 < y ∧ y ≤ 1 then (1 : ℝ) / 2 else 0 ∂volume) =
        (1 : ℝ) / 2 := by
      rw [← integral_indicator measurableSet_Ioi]
      have hfun : (Ioi (0 : ℝ)).indicator
          (fun y => if 0 < y ∧ y ≤ 1 then (1 : ℝ) / 2 else 0) =
          (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ) / 2) := by
        funext y
        by_cases h0 : 0 < y <;> by_cases h1 : y ≤ 1 <;>
          simp [Set.indicator, h0, h1]
      rw [hfun, integral_indicator measurableSet_Ioc]
      norm_num [MeasureTheory.setIntegral_const, Real.volume_Ioc]
    simp_rw [hi]
    rw [integral_const]
    have hbool : ({false, true} : Set Bool).encard = 2 := by
      rw [show ({false, true} : Set Bool) = Set.univ by ext b; cases b <;> simp,
        Set.encard_univ]
      norm_num
    norm_num [Measure.real, Measure.restrict_apply, Measure.count_apply, hbool]

/-- The fair-sign/unit-interval target is a literal probability density on
the exact conventional positive escape reference. -/
theorem uniformEscapeTargetProbabilityDensityCertificate :
    ReferenceProbabilityDensityCertificate escapePositiveReference
      uniformEscapeTargetDensity :=
  ⟨by
      exact integrable_uniformEscapeTargetDensity
    , uniformEscapeTargetDensity_nonneg
    , integral_uniformEscapeTargetDensity_eq_one⟩

lemma measurable_fullEscapeReferenceDensity (L beta A : ℝ) :
    Measurable (fullEscapeReferenceDensity L beta A) := by
  unfold fullEscapeReferenceDensity
  exact (measurable_escapeSquareLogDensity A).mul
    (measurable_escapeInverseDensity A
      (measurable_taggedNormalMarginal _ (measD L beta)))

/-- Flattening the two nested densities preserves the already checked
probability law. -/
theorem fullEscapeReferenceWithDensity_isProbabilityMeasure
    (L beta A : ℝ) (hA : 0 < A) :
    IsProbabilityMeasure
      (escapePositiveReference.withDensity (fullEscapeReferenceDensity L beta A)) := by
  rw [← escapeProjected_physicalPosterior_eq_withDensity_fullEscapeReferenceDensity
    L beta A hA]
  rw [escapeProjected_r7PhysicalToTagged_eq_map_composite]
  letI : IsProbabilityMeasure (scalarPhysicalPosteriorMeasure L beta) :=
    ⟨scalarPhysicalPosteriorMeasure_univ L beta⟩
  exact Measure.isProbabilityMeasure_map
    (measurable_escapeMap_r7PhysicalToTaggedMap L beta A).aemeasurable

/-- The exact flattened full-posterior escape density has nonnegative real
density, is integrable, and has integral one. -/
theorem fullEscapeReferenceProbabilityDensityCertificate
    (L beta A : ℝ) (hA : 0 < A) :
    ReferenceProbabilityDensityCertificate escapePositiveReference
      (fun z => (fullEscapeReferenceDensity L beta A z).toReal) :=
  toReal_probabilityDensityCertificate_of_withDensity
    escapePositiveReference (fullEscapeReferenceDensity L beta A)
    (measurable_fullEscapeReferenceDensity L beta A)
    (fullEscapeReferenceWithDensity_isProbabilityMeasure L beta A hA)

/-- A finite-mass ENNReal density agrees with the real-density construction
obtained by `toReal` and `ofReal`. -/
theorem realDensityMeasure_toReal_eq_withDensity
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ENNReal)
    (hf : Measurable f) (hprob : IsProbabilityMeasure (μ.withDensity f)) :
    realDensityMeasure μ (fun x => (f x).toReal) = μ.withDensity f := by
  have hmass : ∫⁻ x, f x ∂μ = 1 := by
    calc
      ∫⁻ x, f x ∂μ = (μ.withDensity f) Set.univ := by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ = 1 := hprob.measure_univ
  have hfinite : ∫⁻ x, f x ∂μ ≠ ∞ := by simp [hmass]
  have hae : ∀ᵐ x ∂μ, f x < ∞ := ae_lt_top hf hfinite
  unfold realDensityMeasure
  apply withDensity_congr_ae
  filter_upwards [hae] with x hx
  exact ENNReal.ofReal_toReal hx.ne

/-- The real-density measure used by the conventional TV theorem is exactly
the literal full physical posterior after the checked tagged and escape
coordinate maps. -/
theorem escapeProjected_physicalPosterior_eq_realDensityMeasure
    (L beta A : ℝ) (hA : 0 < A) :
    escapeProjected A
      (Measure.map (VPSP.R7SelectedRootTaggedRestrictionTransport20260923.r7PhysicalToTaggedMap
        L beta) (scalarPhysicalPosteriorMeasure L beta)) =
      realDensityMeasure escapePositiveReference
        (fun z => (fullEscapeReferenceDensity L beta A z).toReal) := by
  rw [escapeProjected_physicalPosterior_eq_withDensity_fullEscapeReferenceDensity
    L beta A hA]
  exact (realDensityMeasure_toReal_eq_withDensity
    escapePositiveReference (fullEscapeReferenceDensity L beta A)
    (measurable_fullEscapeReferenceDensity L beta A)
    (fullEscapeReferenceWithDensity_isProbabilityMeasure L beta A hA)).symm

/-- On every positive escape fibre at a literal scalar critical root, the
real flattened full-posterior density is exactly the source's scalar `q_L`
density divided by two.  This is the precise finite-parameter input for a
future pointwise or `L¹` convergence theorem. -/
theorem fullEscapeReferenceDensity_toReal_eq_half_sourceQL_of_scalar_root
    (L T A : ℝ) (s : EscapeSign) (r : ℝ)
    (hT : 0 ≤ T)
    (hroot : VPSP.R7LogTailScalarPhaseRootAtoms.scalarLogTailPhase
      1 L ((1 : ℝ) / 2) T = 0)
    (hscale : A = Real.log (1 + T))
    (hA : 0 < A) (hr : 0 < r)
    (hK : 0 < VPSP.R7LogTailScalarEquation49Normalizer.scalarEquation49K
      L ((1 : ℝ) / 2)) :
    (fullEscapeReferenceDensity L ((1 : ℝ) / 2) A (s, r)).toReal =
      criticalSourceQL L A r / 2 := by
  rw [fullEscapeReferenceDensity_critical_eq_half_sourceQL_of_scalar_root
    L T A s r hT hroot hscale hA hr hK]
  rw [ENNReal.toReal_ofReal]
  exact div_nonneg (criticalSourceQL_pos L A r hA hr hK).le (by norm_num)

/-- The singular Jacobian correction in `q_L` tends to one at every fixed
positive escape coordinate once the manuscript scale diverges. -/
theorem tendsto_criticalEscapeH_mul_atTop_one
    {ι : Type*} {l : Filter ι} [l.NeBot]
    (A : ι → ℝ) (hA : Tendsto A l atTop) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun i => VPSP.R7CriticalEscapeHGAlgebra20260924.criticalEscapeH
      (A i * r)) l (𝓝 1) := by
  have hAr : Tendsto (fun i => A i * r) l atTop := hA.atTop_mul_const hr
  have hneg : Tendsto (fun i => -(A i * r)) l atBot :=
    Filter.tendsto_neg_atBot_iff.mpr hAr
  have hexp : Tendsto (fun i => Real.exp (-(A i * r))) l (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hbase : Tendsto (fun i => 1 - Real.exp (-(A i * r))) l (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hexp
  unfold VPSP.R7CriticalEscapeHGAlgebra20260924.criticalEscapeH
  have hp := (Real.continuousAt_rpow_const (1 : ℝ) (-((1 : ℝ) / 2))
    (Or.inl one_ne_zero)).tendsto.comp hbase
  norm_num at hp ⊢
  exact hp

/-- The conventional fair-sign/uniform-interval probability measure. -/
def uniformEscapeTargetMeasure : Measure (EscapeSign × ℝ) :=
  realDensityMeasure escapePositiveReference uniformEscapeTargetDensity

instance : IsProbabilityMeasure uniformEscapeTargetMeasure :=
  realDensityMeasure_isProbabilityMeasure_of_certificate
    uniformEscapeTargetProbabilityDensityCertificate

/-- Once the exact full density is placed against the uniform target on the
same conventional reference, event-supremum TV is exactly half of their
real-density `L¹` distance.  This theorem isolates the remaining analytic
obligation: proving that this displayed density distance tends to zero. -/
theorem fullToUniformSetwiseTV_eq_densityTV
    (L beta A : ℝ) (hA : 0 < A) :
    sSup (measureEventDiscrepancies
      (realDensityMeasure escapePositiveReference
        (fun z => (fullEscapeReferenceDensity L beta A z).toReal))
      uniformEscapeTargetMeasure) =
      physicalDensityTV escapePositiveReference
        (fun z => (fullEscapeReferenceDensity L beta A z).toReal)
        uniformEscapeTargetDensity := by
  unfold uniformEscapeTargetMeasure
  exact csSup_measureEventDiscrepancies_eq_physicalDensityTV_of_certificates
    escapePositiveReference
    (fun z => (fullEscapeReferenceDensity L beta A z).toReal)
    uniformEscapeTargetDensity
    (measurable_fullEscapeReferenceDensity L beta A).ennreal_toReal
    measurable_uniformEscapeTargetDensity
    (fullEscapeReferenceProbabilityDensityCertificate L beta A hA)
    uniformEscapeTargetProbabilityDensityCertificate

/-- The same equality stated directly for the literal pushed-forward
physical posterior, rather than for an extensionally equal density measure. -/
theorem actualFullToUniformSetwiseTV_eq_densityTV
    (L beta A : ℝ) (hA : 0 < A) :
    sSup (measureEventDiscrepancies
      (escapeProjected A
        (Measure.map
          (VPSP.R7SelectedRootTaggedRestrictionTransport20260923.r7PhysicalToTaggedMap
            L beta)
          (scalarPhysicalPosteriorMeasure L beta)))
      uniformEscapeTargetMeasure) =
      physicalDensityTV escapePositiveReference
        (fun z => (fullEscapeReferenceDensity L beta A z).toReal)
        uniformEscapeTargetDensity := by
  rw [escapeProjected_physicalPosterior_eq_realDensityMeasure L beta A hA]
  exact fullToUniformSetwiseTV_eq_densityTV L beta A hA

end
end VPSP.R7UniformEscapeTargetMiddleware20260924

#print axioms VPSP.R7UniformEscapeTargetMiddleware20260924.integral_uniformEscapeTargetDensity_eq_one
#print axioms VPSP.R7UniformEscapeTargetMiddleware20260924.uniformEscapeTargetProbabilityDensityCertificate
#print axioms VPSP.R7UniformEscapeTargetMiddleware20260924.fullEscapeReferenceProbabilityDensityCertificate
#print axioms VPSP.R7UniformEscapeTargetMiddleware20260924.escapeProjected_physicalPosterior_eq_realDensityMeasure
#print axioms VPSP.R7UniformEscapeTargetMiddleware20260924.fullEscapeReferenceDensity_toReal_eq_half_sourceQL_of_scalar_root
#print axioms VPSP.R7UniformEscapeTargetMiddleware20260924.tendsto_criticalEscapeH_mul_atTop_one
#print axioms VPSP.R7UniformEscapeTargetMiddleware20260924.fullToUniformSetwiseTV_eq_densityTV
#print axioms VPSP.R7UniformEscapeTargetMiddleware20260924.actualFullToUniformSetwiseTV_eq_densityTV
