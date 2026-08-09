import Research.NoiseSelectedRectification.P2NSRSCanonicalComplementSuppression
import Research.NoiseSelectedRectification.P1EnergyGapPosteriorTail
import Research.NoiseSelectedRectification.P1ActualPosteriorAssembly

/-!
# Integrated Gaussian tail for the promoted NSR-S allocation

The geometric near-level allocation has a pointwise residual barrier.  This
module turns that already-derived barrier into a genuine integral estimate
under any probability prior.  It deliberately does not supply the NSR-S
evidence lower bound or a Hausdorff/coarea mass: those remain the N1/N2
normal-coordinate obligations.  Its purpose is narrower and exact: once a
posterior numerator is restricted to the promoted allocation's complement,
the complement has one literal exponentially small bound rather than an
unintegrated pointwise slogan.
-/

namespace VPSP.P2NSRSPromotedComplementTail

open Filter MeasureTheory Set Topology
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P1EnergyGapComplement
open VPSP.P1EnergyGapPosteriorTail

noncomputable section

/-- The actual nonnegative residual energy.  It is derived from the literal
NSR-S residual and is not a posterior-side field. -/
def residualEnergy
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) : NSRSAmbient d → ℝ :=
  fun x => ‖data.residual x‖ ^ 2

theorem continuous_residualEnergy
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) :
    Continuous (residualEnergy data) := by
  unfold residualEnergy NSRSFibreSkeleton.residual
  exact ((hclean.1.continuous.sub continuous_const).norm).pow 2

theorem measurable_residualEnergy
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) :
    Measurable (residualEnergy data) :=
  (continuous_residualEnergy data hclean).measurable

theorem residualEnergy_nonneg
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (x : NSRSAmbient d) :
    0 ≤ residualEnergy data x := by
  unfold residualEnergy
  positivity

/-- The NSR-S likelihood is definitionally the generic Gaussian energy-gap
likelihood for its literal residual energy. -/
theorem residualGaussianLikelihood_eq_energyGapLikelihood
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (epsilon : ℝ) :
    residualGaussianLikelihood data epsilon = energyGapLikelihood (residualEnergy data) epsilon := by
  rfl

/-- The promoted allocation gives a true unnormalised posterior-tail bound
under every probability prior.  The integration region is exactly the
complement of the Borel near-level allocation; no second radius, envelope, or
tail measure appears. -/
theorem setIntegral_residualGaussianLikelihood_le_promoted_gap_exponential
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ x in (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ,
      residualGaussianLikelihood data epsilon x ∂mu) ≤
      Real.exp (-(Classical.choose hnonescape ^ 2 / (2 * epsilon ^ 2))) := by
  rw [residualGaussianLikelihood_eq_energyGapLikelihood]
  have htail := setIntegral_energyGapLikelihood_le_gapExponential
    (delta := Classical.choose hnonescape ^ 2) mu
    (measurable_residualEnergy data hclean)
    (residualEnergy_nonneg data) hepsilon
    (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ
    (measurableSet_nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne).compl
    (fun x hx => residual_sq_lower_bound_outside_nearLevelCanonicalAllocatedRegion
      data hclean howner hnonescape hne hx)
  simpa only [neg_div] using htail

/-- The same promoted complement controls every bounded scalar posterior
numerator.  This is the required scalar-to-bounded-Lipschitz transfer at the
allocation level: no observable-specific physical region is chosen.  The
evidence lower bound needed after normalization remains a separate N3 node. -/
theorem norm_setIntegral_test_mul_residualGaussianLikelihood_le_promoted_gap
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (test : NSRSAmbient d → ℝ) (bound : ℝ)
    (hbound : ∀ x, ‖test x‖ ≤ bound)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ‖∫ x in (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ,
      test x * residualGaussianLikelihood data epsilon x ∂mu‖ ≤
      bound * Real.exp (-(Classical.choose hnonescape ^ 2 / (2 * epsilon ^ 2))) := by
  have hlike_nonneg : ∀ x, 0 ≤ residualGaussianLikelihood data epsilon x :=
    fun x => Real.exp_nonneg _
  have hlike_integrable : Integrable (residualGaussianLikelihood data epsilon) mu := by
    rw [residualGaussianLikelihood_eq_energyGapLikelihood]
    exact integrable_energyGapLikelihood mu (measurable_residualEnergy data hclean)
      (residualEnergy_nonneg data) hepsilon
  have hscalar := setIntegral_residualGaussianLikelihood_le_promoted_gap_exponential
    data hclean howner hnonescape hne mu hepsilon
  have hbound_nonneg : 0 ≤ bound := by
    rcases hne with ⟨x, _⟩
    exact (norm_nonneg _).trans (hbound x)
  calc
    ‖∫ x in (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ,
        test x * residualGaussianLikelihood data epsilon x ∂mu‖ ≤
        bound * ∫ x in (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ,
          residualGaussianLikelihood data epsilon x ∂mu :=
      VPSP.P1ActualPosteriorAssembly.norm_setIntegral_test_mul_le_scalarComplement mu
        (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ test
        (residualGaussianLikelihood data epsilon) bound hbound hlike_nonneg hlike_integrable.integrableOn
    _ ≤ bound * Real.exp (-(Classical.choose hnonescape ^ 2 / (2 * epsilon ^ 2))) :=
      mul_le_mul_of_nonneg_left hscalar hbound_nonneg

end

end VPSP.P2NSRSPromotedComplementTail

#print axioms VPSP.P2NSRSPromotedComplementTail.continuous_residualEnergy
#print axioms VPSP.P2NSRSPromotedComplementTail.setIntegral_residualGaussianLikelihood_le_promoted_gap_exponential
#print axioms VPSP.P2NSRSPromotedComplementTail.norm_setIntegral_test_mul_residualGaussianLikelihood_le_promoted_gap
