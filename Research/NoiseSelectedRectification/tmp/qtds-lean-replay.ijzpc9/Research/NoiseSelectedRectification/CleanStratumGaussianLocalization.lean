import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Research.NoiseSelectedRectification.CountableStratifiedGaussianPosteriorSelection

/-!
# Clean-stratum Gaussian localization

This module supplies the missing analytic bridge between geometric local
charts and the finite/countable codimension selectors.  It deliberately keeps
three layers separate.

1. `cleanProductProfile_localizes` is a genuine local theorem.  In a product
   chart, dominated convergence collapses the rescaled normal Gaussian profile
   onto the tangential density, and Fubini identifies the coefficient as the
   product of tangential mass and normal Gaussian mass.
2. `pointwise_localization_does_not_control_countable_mass` records the sharp
   diagonal-spike obstruction: branchwise localization is not enough for a
   countable family.
3. `CountableCleanChartFamily` adds exactly the missing family-tightness
   datum.  Its envelope is geometric/analytic input, while codimension
   selection is delegated to the existing countable selector.

The theorem does not assume that a posterior quotient converges.  It derives
the branch integrals by dominated convergence, derives one simultaneous
summable majorant by integrating the chart envelopes, and only then invokes
the abstract Tannery selector.
-/

namespace VPSP.CleanStratumGaussianLocalization

open Filter Topology MeasureTheory
open scoped BigOperators
open VPSP.CountableStratifiedGaussianPosteriorSelection

noncomputable section

/-! ## One clean product chart -/

variable {S N : Type*} [MeasurableSpace S] [MeasurableSpace N]
variable (muS : Measure S) (muN : Measure N)
variable [SFinite muS] [SFinite muN]

/-- **Clean product-chart localization.**  After the geometric change of
variables and the normal rescaling have been performed, the chart integrand
has the form

`density epsilon (s,n) * normalKernel n`.

If the rescaled density converges to a tangential density and the full product
is controlled by one integrable chart envelope, its integral converges to the
intrinsic tangential coefficient times the normal Gaussian mass.  The result
is stated for an abstract normal kernel so it applies to one-dimensional
Morse--Bott tubes and to finite-dimensional Gaussian normal profiles once the
corresponding normal coordinates have been constructed.
-/
theorem cleanProductProfile_localizes
    (normalKernel : N → ℝ)
    (density : ℝ → S × N → ℝ)
    (tangentDensity : S → ℝ)
    (envelope : S × N → ℝ)
    (henvelope : Integrable envelope (muS.prod muN))
    (hmeas : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable
        (fun p ↦ density epsilon p * normalKernel p.2)
        (muS.prod muN))
    (hdom : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᵐ p ∂(muS.prod muN),
        ‖density epsilon p * normalKernel p.2‖ ≤ envelope p)
    (hpointwise : ∀ᵐ p ∂(muS.prod muN),
      Tendsto (fun epsilon : ℝ ↦ density epsilon p)
        (𝓝[>] (0 : ℝ)) (𝓝 (tangentDensity p.1))) :
    Tendsto
      (fun epsilon : ℝ ↦
        ∫ p, density epsilon p * normalKernel p.2 ∂(muS.prod muN))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∫ s, tangentDensity s ∂muS) *
        ∫ n, normalKernel n ∂muN)) := by
  have hlimit : ∀ᵐ p ∂(muS.prod muN),
      Tendsto
        (fun epsilon : ℝ ↦ density epsilon p * normalKernel p.2)
        (𝓝[>] (0 : ℝ))
        (𝓝 (tangentDensity p.1 * normalKernel p.2)) := by
    filter_upwards [hpointwise] with p hp
    exact hp.mul tendsto_const_nhds
  have htendsto := tendsto_integral_filter_of_dominated_convergence
    envelope hmeas hdom henvelope hlimit
  rw [integral_prod_mul tangentDensity normalKernel] at htendsto
  exact htendsto

/-- The unnormalized one-dimensional standard Gaussian normal profile. -/
def oneNormalGaussianProfile (u : ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * u ^ 2)

/-- Exact normal mass used by a codimension-one clean stratum. -/
theorem integral_oneNormalGaussianProfile :
    ∫ u : ℝ, oneNormalGaussianProfile u =
      Real.sqrt (2 * Real.pi) := by
  rw [show (∫ u : ℝ, oneNormalGaussianProfile u) =
      ∫ u : ℝ, Real.exp (-(1 / 2 : ℝ) * u ^ 2) by rfl,
    integral_gaussian]
  congr 1
  ring

/-- Codimension-one Gaussian specialization of
`cleanProductProfile_localizes`.  The geometric coefficient is the intrinsic
tangential density integral multiplied by the exact normal mass
`sqrt (2*pi)`; it is not left as an unnamed branch constant. -/
theorem cleanOneNormalGaussianProfile_localizes
    (density : ℝ → S × ℝ → ℝ)
    (tangentDensity : S → ℝ)
    (envelope : S × ℝ → ℝ)
    (henvelope : Integrable envelope (muS.prod volume))
    (hmeas : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable
        (fun p ↦ density epsilon p * oneNormalGaussianProfile p.2)
        (muS.prod volume))
    (hdom : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᵐ p ∂(muS.prod volume),
        ‖density epsilon p * oneNormalGaussianProfile p.2‖ ≤ envelope p)
    (hpointwise : ∀ᵐ p ∂(muS.prod volume),
      Tendsto (fun epsilon : ℝ ↦ density epsilon p)
        (𝓝[>] (0 : ℝ)) (𝓝 (tangentDensity p.1))) :
    Tendsto
      (fun epsilon : ℝ ↦
        ∫ p, density epsilon p * oneNormalGaussianProfile p.2
          ∂(muS.prod volume))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∫ s, tangentDensity s ∂muS) *
        Real.sqrt (2 * Real.pi))) := by
  have h := cleanProductProfile_localizes muS volume
    oneNormalGaussianProfile density tangentDensity envelope
    henvelope hmeas hdom hpointwise
  simpa [integral_oneNormalGaussianProfile] using h

/-! ## Counterexample before the countable theorem -/

/-- Branchwise chart limits and summability at each positive scale do not
control the total localized mass.  The escaping diagonal spike is the minimal
counterexample, so any countable clean-stratum theorem must contain a
simultaneous tightness hypothesis rather than merely pointwise IFT charts. -/
theorem pointwise_localization_does_not_control_countable_mass :
    (∀ n : ℕ, Tendsto
      (fun k : ℕ ↦
        VPSP.RadialTwistMidpointRegularLocalFamily.tannerySpike k n)
      atTop (𝓝 (0 : ℝ))) ∧
    (∀ k : ℕ, Summable
      (VPSP.RadialTwistMidpointRegularLocalFamily.tannerySpike k)) ∧
    Summable (fun _n : ℕ ↦ (0 : ℝ)) ∧
    ¬ Tendsto
      (fun k : ℕ ↦ ∑' n : ℕ,
        VPSP.RadialTwistMidpointRegularLocalFamily.tannerySpike k n)
      atTop (𝓝 (0 : ℝ)) :=
  no_countable_selection_without_uniform_tightness

/-! ## A reusable countable clean-chart interface -/

variable {I X : Type*} [MeasurableSpace X]

/-- Localized clean charts indexed by strata.  `profile` is the actual
rescaled chart integrand (including source density, normal Gaussian, and
Jacobian).  The fields express geometric inputs, not the desired posterior
conclusion:

* pointwise chart convergence;
* an integrable envelope for each chart;
* one summable sequence of envelope masses across all charts;
* positive nondegenerate limiting coefficients.

The same carrier `X` may be a disjoint union of heterogeneous chart-coordinate
spaces, so different normal codimensions remain possible while the external
power records their Gaussian scaling.
-/
structure CountableCleanChartFamily (mu : Measure X) where
  minimumCodimension : ℕ
  codimension : I → ℕ
  minimum_le : ∀ i, minimumCodimension ≤ codimension i
  minimum_attained : ∃ i, codimension i = minimumCodimension
  profile : ℝ → I → X → ℝ
  limitingProfile : I → X → ℝ
  envelope : I → X → ℝ
  profile_measurable : ∀ epsilon i,
    AEStronglyMeasurable (profile epsilon i) mu
  envelope_integrable : ∀ i, Integrable (envelope i) mu
  envelope_nonneg : ∀ i x, 0 ≤ envelope i x
  profile_le_envelope : ∀ (epsilon : ℝ), 0 < epsilon → epsilon < 1 →
    ∀ i x, ‖profile epsilon i x‖ ≤ envelope i x
  profile_tendsto : ∀ i, ∀ᵐ x ∂mu,
    Tendsto (fun epsilon : ℝ ↦ profile epsilon i x)
      (𝓝[>] (0 : ℝ)) (𝓝 (limitingProfile i x))
  coefficient_pos : ∀ i, 0 < ∫ x, limitingProfile i x ∂mu
  envelopeMass_summable : Summable (fun i ↦ ∫ x, envelope i x ∂mu)

variable {mu : Measure X}

def chartCoefficient (family : CountableCleanChartFamily (I := I) mu)
    (i : I) : ℝ :=
  ∫ x, family.limitingProfile i x ∂mu

def chartEnvelopeMass (family : CountableCleanChartFamily (I := I) mu)
    (i : I) : ℝ :=
  ∫ x, family.envelope i x ∂mu

def chartIntegral (family : CountableCleanChartFamily (I := I) mu)
    (epsilon : ℝ) (i : I) : ℝ :=
  ∫ x, family.profile epsilon i x ∂mu

/-- The codimension-normalized contribution generated by a clean chart. -/
def localizedContribution (family : CountableCleanChartFamily (I := I) mu)
    (epsilon : ℝ) (i : I) : ℝ :=
  epsilon ^ (family.codimension i - family.minimumCodimension) *
    chartIntegral family epsilon i

theorem chartEnvelopeMass_nonneg
    (family : CountableCleanChartFamily (I := I) mu) (i : I) :
    0 ≤ chartEnvelopeMass family i := by
  exact integral_nonneg_of_ae (ae_of_all mu (family.envelope_nonneg i))

/-- Each clean chart integral converges to its intrinsic geometric
coefficient.  This is DCT at the chart level, not an assumed branch limit. -/
theorem chartIntegral_tendsto_chartCoefficient
    (family : CountableCleanChartFamily (I := I) mu) (i : I) :
    Tendsto (fun epsilon : ℝ ↦ chartIntegral family epsilon i)
      (𝓝[>] (0 : ℝ)) (𝓝 (chartCoefficient family i)) := by
  apply tendsto_integral_filter_of_dominated_convergence (family.envelope i)
  · exact Filter.Eventually.of_forall fun epsilon ↦
      family.profile_measurable epsilon i
  · have hlt : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), epsilon < 1 :=
      Filter.Eventually.filter_mono inf_le_left
        (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [self_mem_nhdsWithin, hlt] with epsilon hepsilon hepsilonOne
    exact ae_of_all mu
      (family.profile_le_envelope epsilon hepsilon hepsilonOne i)
  · exact family.envelope_integrable i
  · exact family.profile_tendsto i

theorem norm_chartIntegral_le_chartEnvelopeMass
    (family : CountableCleanChartFamily (I := I) mu)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilonOne : epsilon < 1)
    (i : I) :
    ‖chartIntegral family epsilon i‖ ≤ chartEnvelopeMass family i := by
  exact norm_integral_le_of_norm_le (family.envelope_integrable i)
    (ae_of_all mu
      (family.profile_le_envelope epsilon hepsilon hepsilonOne i))

theorem chartCoefficient_le_chartEnvelopeMass
    (family : CountableCleanChartFamily (I := I) mu) (i : I) :
    chartCoefficient family i ≤ chartEnvelopeMass family i := by
  have hnorm : ‖chartCoefficient family i‖ ≤ chartEnvelopeMass family i := by
    exact norm_integral_le_of_norm_le (family.envelope_integrable i) <| by
      have hlimitBound : ∀ᵐ x ∂mu,
          ‖family.limitingProfile i x‖ ≤ family.envelope i x := by
        filter_upwards [family.profile_tendsto i] with x hx
        have hclosed : IsClosed {y : ℝ | ‖y‖ ≤ family.envelope i x} :=
          isClosed_le continuous_norm continuous_const
        apply hclosed.mem_of_tendsto hx
        have hlt : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), epsilon < 1 :=
          Filter.Eventually.filter_mono inf_le_left
            (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
        filter_upwards [self_mem_nhdsWithin, hlt] with epsilon hepsilon hepsilonOne
        exact family.profile_le_envelope epsilon hepsilon hepsilonOne i x
      exact hlimitBound
  simpa [Real.norm_eq_abs] using
    (le_abs_self (chartCoefficient family i)).trans hnorm

theorem summable_chartCoefficient
    (family : CountableCleanChartFamily (I := I) mu) :
    Summable (chartCoefficient family) := by
  exact family.envelopeMass_summable.of_nonneg_of_le
    (fun i ↦ (family.coefficient_pos i).le)
    (chartCoefficient_le_chartEnvelopeMass family)

variable [Countable I]

/-- The chart family canonically supplies all geometric coefficient data
required by countable codimension selection. -/
def toCountableStratifiedData
    (family : CountableCleanChartFamily (I := I) mu) :
    CountableStratifiedData I where
  minimumCodimension := family.minimumCodimension
  codimension := family.codimension
  coefficient := chartCoefficient family
  minimum_le := family.minimum_le
  minimum_attained := family.minimum_attained
  coefficient_pos := family.coefficient_pos
  leading_summable := by
    exact (summable_chartCoefficient family).of_nonneg_of_le
      (fun i ↦ by
        by_cases hi : family.codimension i = family.minimumCodimension
        · simpa [hi, chartCoefficient] using (family.coefficient_pos i).le
        · simp [hi])
      (fun i ↦ by
        by_cases hi : family.codimension i = family.minimumCodimension
        · simp [hi]
        · simpa [hi, chartCoefficient] using (family.coefficient_pos i).le)

omit [Countable I] in
/-- Branchwise clean-chart contributions have exactly the codimension-selected
limit expected by the abstract selector. -/
theorem localizedContribution_tendsto
    (family : CountableCleanChartFamily (I := I) mu) (i : I) :
    Tendsto (fun epsilon : ℝ ↦ localizedContribution family epsilon i)
      (𝓝[>] (0 : ℝ))
      (𝓝 (if family.codimension i = family.minimumCodimension then
        chartCoefficient family i else 0)) := by
  by_cases hi : family.codimension i = family.minimumCodimension
  · simpa [localizedContribution, hi] using
      chartIntegral_tendsto_chartCoefficient family i
  · have hlt : family.minimumCodimension < family.codimension i :=
      lt_of_le_of_ne (family.minimum_le i) (Ne.symm hi)
    have hsub : 0 < family.codimension i - family.minimumCodimension :=
      Nat.sub_pos_of_lt hlt
    have hpow : Tendsto
        (fun epsilon : ℝ ↦
          epsilon ^ (family.codimension i - family.minimumCodimension))
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have hfull : Tendsto
          (fun epsilon : ℝ ↦
            epsilon ^ (family.codimension i - family.minimumCodimension))
          (𝓝 (0 : ℝ))
          (𝓝 ((0 : ℝ) ^
            (family.codimension i - family.minimumCodimension))) :=
        continuousAt_id.pow _
      simpa only [nhdsWithin, zero_pow hsub.ne'] using
        hfull.mono_left inf_le_left
    simpa [localizedContribution, hi] using
      hpow.mul (chartIntegral_tendsto_chartCoefficient family i)

omit [Countable I] in
/-- Integrating the family envelopes gives one simultaneous summable Tannery
majorant.  This is the quantifier upgrade unavailable from pointwise IFT
charts alone. -/
theorem eventually_localizedContribution_le_chartEnvelopeMass
    (family : CountableCleanChartFamily (I := I) mu) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
      ‖localizedContribution family epsilon i‖ ≤
        chartEnvelopeMass family i := by
  have hlt : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), epsilon < 1 :=
    Filter.Eventually.filter_mono inf_le_left
      (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [self_mem_nhdsWithin, hlt] with epsilon hepsilon hepsilonOne
  intro i
  have hpowNonneg :
      0 ≤ epsilon ^ (family.codimension i - family.minimumCodimension) :=
    pow_nonneg hepsilon.le _
  have hpowLe :
      epsilon ^ (family.codimension i - family.minimumCodimension) ≤ 1 :=
    pow_le_one₀ hepsilon.le hepsilonOne.le
  rw [localizedContribution, norm_mul, Real.norm_eq_abs,
    abs_of_nonneg hpowNonneg]
  exact (mul_le_mul_of_nonneg_left
      (norm_chartIntegral_le_chartEnvelopeMass family hepsilon hepsilonOne i)
      hpowNonneg).trans
    (by
      simpa using mul_le_mul_of_nonneg_right hpowLe
        (chartEnvelopeMass_nonneg family i))

/-- **Countable clean-stratum Gaussian selection.**  Geometric chart
localization and family tightness imply normalized posterior branch selection;
the posterior limit itself is not a hypothesis.  Finite families are included
as a special case because their envelope-mass sequence is automatically
summable once the individual chart envelopes are integrable. -/
theorem posteriorWeight_tendsto_selectedWeight
    (family : CountableCleanChartFamily (I := I) mu) (i : I) :
    Tendsto
      (fun epsilon : ℝ ↦ posteriorWeight
        (localizedContribution family) epsilon i)
      (𝓝[>] (0 : ℝ))
      (𝓝 (selectedWeight (toCountableStratifiedData family) i)) := by
  exact posteriorWeight_tendsto_selectedWeight_of_tannery
    (toCountableStratifiedData family)
    (localizedContribution family)
    (chartEnvelopeMass family)
    family.envelopeMass_summable
    (by simpa [toCountableStratifiedData] using
      localizedContribution_tendsto family)
    (eventually_localizedContribution_le_chartEnvelopeMass family)
    i

end

end VPSP.CleanStratumGaussianLocalization

#print axioms VPSP.CleanStratumGaussianLocalization.cleanProductProfile_localizes
#print axioms VPSP.CleanStratumGaussianLocalization.integral_oneNormalGaussianProfile
#print axioms VPSP.CleanStratumGaussianLocalization.cleanOneNormalGaussianProfile_localizes
#print axioms VPSP.CleanStratumGaussianLocalization.pointwise_localization_does_not_control_countable_mass
#print axioms VPSP.CleanStratumGaussianLocalization.chartIntegral_tendsto_chartCoefficient
#print axioms VPSP.CleanStratumGaussianLocalization.eventually_localizedContribution_le_chartEnvelopeMass
#print axioms VPSP.CleanStratumGaussianLocalization.posteriorWeight_tendsto_selectedWeight
