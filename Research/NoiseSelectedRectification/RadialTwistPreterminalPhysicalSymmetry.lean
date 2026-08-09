import Research.NoiseSelectedRectification.RadialTwistPreterminalThreeWayQuotient
import Research.NoiseSelectedRectification.RadialTwistMidpointOddNumeratorCancellation

/-!
# Componentwise midpoint cancellation for the fixed physical allocation

The midpoint cancellation previously established for the full numerator is
stronger than a final quotient identity.  The three source labels used by the
preterminal route are each invariant under source reflection, so the *actual*
vector integral on every labelled piece vanishes separately.  This is useful
because it preserves the literal regular/caustic/exterior allocation rather
than replacing it with a target-adaptive core.

This is one N5 ingredient only.  It supplies exact vector component limits at
the symmetric midpoint; it does not provide the scalar component limits or a
uniform preterminal regime.
-/

namespace VPSP.RadialTwistPreterminalPhysicalSymmetry

open MeasureTheory Set
open scoped Topology
open VPSP.GaussianRadialTwist
open VPSP.RadialTwistPreterminalPhysicalAllocation
open VPSP.RadialTwistPreterminalPhysicalComponents
open VPSP.RadialTwistPreterminalThreeWayQuotient
open VPSP.RadialTwistMidpointOddNumeratorCancellation
open VPSP.RadialTwistPositiveNoiseNumerator
open VPSP.RadialTwistBalancedBadTubeMass
open VPSP.RadialTwistBalancedPhaseGeometry

noncomputable section

private theorem radiusSquared_neg (x : ℝ × ℝ) :
    radiusSquared (-x) = radiusSquared x := by
  simp [radiusSquared]

/-- A measurable reflection-invariant source set preserves the restricted
standard Gaussian measure. -/
private theorem standardGaussianMeasure_restrict_measurePreserving_neg
    (s : Set (ℝ × ℝ)) (hs : MeasurableSet s)
    (hneg : ∀ x : ℝ × ℝ, x ∈ s ↔ -x ∈ s) :
    MeasurePreserving (fun x : ℝ × ℝ => -x)
      (VPSP.GaussianRadialTwistDifferential.standardGaussianMeasure.restrict s)
      (VPSP.GaussianRadialTwistDifferential.standardGaussianMeasure.restrict s) := by
  have hpreimage : (fun x : ℝ × ℝ => -x) ⁻¹' s = s := by
    ext x
    exact (hneg x).symm
  have hpres := standardGaussianMeasure_measurePreserving_neg.restrict_preimage hs
  rw [hpreimage] at hpres
  exact hpres

/-- An odd, integrable source integrand has zero integral over every
measurable reflection-invariant source set.  This is a restricted-measure
argument, so no cancellation of undefined set integrals is used. -/
theorem setIntegral_eq_zero_of_odd_neg
    (s : Set (ℝ × ℝ)) (hs : MeasurableSet s)
    (hneg : ∀ x : ℝ × ℝ, x ∈ s ↔ -x ∈ s)
    (f : (ℝ × ℝ) → ℝ × ℝ)
    (hf : Integrable f VPSP.GaussianRadialTwistDifferential.standardGaussianMeasure)
    (hodd : ∀ x : ℝ × ℝ, f (-x) = -f x) :
    (∫ x in s, f x ∂VPSP.GaussianRadialTwistDifferential.standardGaussianMeasure) = 0 := by
  let μ : Measure (ℝ × ℝ) :=
    VPSP.GaussianRadialTwistDifferential.standardGaussianMeasure.restrict s
  have hpres : MeasurePreserving (fun x : ℝ × ℝ => -x) μ μ := by
    simpa [μ] using standardGaussianMeasure_restrict_measurePreserving_neg s hs hneg
  have hfμ : Integrable f μ := by
    change IntegrableOn f s VPSP.GaussianRadialTwistDifferential.standardGaussianMeasure
    exact hf.integrableOn
  have hfneg : Integrable (fun x => f (-x)) μ := by
    have hcomp := hpres.integrable_comp_of_integrable hfμ
    simpa [Function.comp_def] using hcomp
  have hinvariant : (∫ x, f (-x) ∂μ) = ∫ x, f x ∂μ := by
    have hemb : MeasurableEmbedding (fun x : ℝ × ℝ => -x) :=
      (Homeomorph.neg (ℝ × ℝ)).measurableEmbedding
    exact hpres.integral_comp hemb f
  have hpair : (∫ x, f x + f (-x) ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    exact Filter.Eventually.of_forall fun x => by
      change f x + f (-x) = 0
      rw [hodd]
      exact add_neg_cancel (f x)
  have hsum : (∫ x, f x ∂μ) + ∫ x, f x ∂μ = 0 := by
    calc
      (∫ x, f x ∂μ) + ∫ x, f x ∂μ =
          (∫ x, f x ∂μ) + ∫ x, f (-x) ∂μ := by rw [hinvariant]
      _ = ∫ x, f x + f (-x) ∂μ := (integral_add hfμ hfneg).symm
      _ = 0 := hpair
  have htwo : (2 : ℝ) • (∫ x, f x ∂μ) = 0 := by
    simpa only [two_smul ℝ] using hsum
  have hzero : (∫ x, f x ∂μ) = 0 := by
    rcases smul_eq_zero.mp htwo with htwoZero | hresult
    · norm_num at htwoZero
    · exact hresult
  simpa [μ] using hzero

/-- Every physical preterminal source label is invariant under central
reflection, because its membership is expressed entirely through squared
radius. -/
theorem preterminalPhysicalSource_neg_invariant
    (kappa : ℝ) (part : PreterminalPhysicalPart) (x : ℝ × ℝ) :
    x ∈ preterminalPhysicalSource kappa part ↔ -x ∈ preterminalPhysicalSource kappa part := by
  cases part <;> simp only [preterminalPhysicalSource]
  · unfold preterminalRegularSourceSet
    have hcaustic : x ∈ preterminalCausticSourceSet kappa ↔
        -x ∈ preterminalCausticSourceSet kappa := by
      unfold preterminalCausticSourceSet
      constructor
      · intro hx
        rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
        apply Set.mem_iUnion.mpr
        exact ⟨n, by simpa [preterminalCausticSourceTube, positiveCausticSourceTube,
          radiusSquared_neg] using hn⟩
      · intro hx
        rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
        apply Set.mem_iUnion.mpr
        exact ⟨n, by simpa [preterminalCausticSourceTube, positiveCausticSourceTube,
          radiusSquared_neg] using hn⟩
    change (4 ≤ radiusSquared x ∧ x ∉ preterminalCausticSourceSet kappa) ↔
      (4 ≤ radiusSquared (-x) ∧ -x ∉ preterminalCausticSourceSet kappa)
    rw [radiusSquared_neg, hcaustic]
  · unfold preterminalCausticSourceSet
    constructor
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
      apply Set.mem_iUnion.mpr
      exact ⟨n, by simpa [preterminalCausticSourceTube, positiveCausticSourceTube,
        radiusSquared_neg] using hn⟩
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
      apply Set.mem_iUnion.mpr
      exact ⟨n, by simpa [preterminalCausticSourceTube, positiveCausticSourceTube,
        radiusSquared_neg] using hn⟩
  · unfold preterminalExteriorSourceSet
    change radiusSquared x < 4 ↔ radiusSquared (-x) < 4
    rw [radiusSquared_neg]

/-- Each actual labelled vector component is exactly zero at the symmetric
midpoint for every positive refresh.  This supplies the three vector
component limits in that regime without re-partitioning the posterior. -/
theorem midpoint_preterminalVectorPart_zero
    {kappa c : ℝ} (hc : 0 < c) (part : PreterminalPhysicalPart) :
    preterminalVectorPart kappa c (1 / 2 : ℝ) (0 : ℝ × ℝ) part = 0 := by
  unfold preterminalVectorPart preterminalVectorComponent
  apply setIntegral_eq_zero_of_odd_neg
  · cases part <;> simp only [preterminalPhysicalSource]
    · exact measurableSet_preterminalRegularSourceSet kappa
    · exact measurableSet_preterminalCausticSourceSet kappa
    · exact measurableSet_preterminalExteriorSourceSet
  · exact preterminalPhysicalSource_neg_invariant kappa part
  · exact posteriorNumeratorIntegrand_integrable hc (by norm_num) (0 : ℝ × ℝ)
  · exact posteriorNumeratorIntegrand_zero_neg kappa c (1 / 2 : ℝ)

/-- Along the actual squared-refresh midpoint schedule, every labelled vector
component has the zero-refresh limit zero.  This packages the preceding
finite-noise identity in the exact filter needed by the scalar calibration;
it makes no assertion about the three scalar evidence components. -/
theorem tendsto_midpoint_preterminalVectorPart_refreshSquare_zero
    (kappa : ℝ) (part : PreterminalPhysicalPart) :
    Filter.Tendsto
      (fun epsilon : ℝ =>
        preterminalVectorPart kappa (epsilon ^ 2) (1 / 2 : ℝ) (0 : ℝ × ℝ) part)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have heq :
      (fun epsilon : ℝ =>
        preterminalVectorPart kappa (epsilon ^ 2) (1 / 2 : ℝ) (0 : ℝ × ℝ) part) =ᶠ[𝓝[>] 0]
        (fun _epsilon : ℝ => (0 : ℝ × ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact midpoint_preterminalVectorPart_zero (sq_pos_of_pos hepsilon) part
  exact tendsto_const_nhds.congr' heq.symm

end

end VPSP.RadialTwistPreterminalPhysicalSymmetry

#print axioms VPSP.RadialTwistPreterminalPhysicalSymmetry.setIntegral_eq_zero_of_odd_neg
#print axioms VPSP.RadialTwistPreterminalPhysicalSymmetry.preterminalPhysicalSource_neg_invariant
#print axioms VPSP.RadialTwistPreterminalPhysicalSymmetry.midpoint_preterminalVectorPart_zero
#print axioms VPSP.RadialTwistPreterminalPhysicalSymmetry.tendsto_midpoint_preterminalVectorPart_refreshSquare_zero
