import Research.NoiseSelectedRectification.CleanStratumGaussianLocalization

/-!
# Intrinsic tube budgets for countable Gaussian localization

This is the positive, *conditional* half of the P1 program.  It is deliberately
not a rebranding of `CountableCleanChartFamily.envelopeMass_summable`.

The source datum is a Gaussian-weighted tube budget made from four geometric
quantities attached to a chart:

* `normalRadius`: a radius on which its normal coordinates are valid;
* `normalJacobianLower`: a lower normal-Jacobian bound;
* `weightedTangentialSize`: prior-weighted tangential volume, including the
  Gaussian decay at the chart's distance from the origin;
* `overlapMultiplicity`: how many tube charts can cover a point.

The bridge theorem says that a separately established tube estimate by this
quantity yields the summable chart control required by the existing posterior
selection theorem.  The analytic task of proving the tube estimate from an
actual nonlinear map remains external to this short formal bridge; it is not
silently assumed to be a posterior conclusion.
-/

namespace VPSP.P1IntrinsicTubeBudget

open Filter Topology MeasureTheory
open scoped BigOperators
open VPSP.CleanStratumGaussianLocalization
open VPSP.CountableStratifiedGaussianPosteriorSelection

noncomputable section

variable {X : Type*} [MeasurableSpace X]
variable {mu : Measure X}

/-- A chart family before any countable summability conclusion is supplied.
Unlike `CountableCleanChartFamily`, this structure has no `Summable` field. -/
structure IntrinsicCleanChartFamily (mu : Measure X) where
  minimumCodimension : ℕ
  codimension : ℕ → ℕ
  minimum_le : ∀ i, minimumCodimension ≤ codimension i
  minimum_attained : ∃ i, codimension i = minimumCodimension
  profile : ℝ → ℕ → X → ℝ
  limitingProfile : ℕ → X → ℝ
  envelope : ℕ → X → ℝ
  /-- Localized Gaussian likelihood profiles are nonnegative.  This is needed
  to turn normalized branch vectors into genuine probability masses rather
  than merely signed `ℓ¹` vectors. -/
  profile_nonneg : ∀ epsilon i x, 0 ≤ profile epsilon i x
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

/-- The actual chart-envelope mass, defined before any countable tail estimate. -/
def chartEnvelopeMass (family : IntrinsicCleanChartFamily mu) (i : ℕ) : ℝ :=
  ∫ x, family.envelope i x ∂mu

/-- Geometric data from which the countable budget is constructed.  The
`weightedTangentialSize` is where a Gaussian prior and any tangential volume
growth enter; it is not an abstract majorant of the chart integral. -/
structure GaussianTubeGeometry where
  normalRadius : ℕ → ℝ
  /-- In the present scalar-normal budget this is a lower normal scale.  It
  must not be read in codimension greater than one as the rectangular Gram
  product `sqrt(det(A^* A))`: a usable normal window also needs the smallest
  normal singular value, which is tracked separately in the general P1
  target. -/
  normalJacobianLower : ℕ → ℝ
  weightedTangentialSize : ℕ → ℝ
  overlapMultiplicity : ℕ → ℝ
  normalRadius_pos : ∀ i, 0 < normalRadius i
  normalJacobianLower_pos : ∀ i, 0 < normalJacobianLower i
  weightedTangentialSize_nonneg : ∀ i, 0 ≤ weightedTangentialSize i
  overlapMultiplicity_nonneg : ∀ i, 0 ≤ overlapMultiplicity i

/-- The intrinsic Gaussian-tube complexity assigned to a chart.  A small
normal radius or Jacobian necessarily costs complexity, while Gaussian decay
belongs in `weightedTangentialSize`. -/
def gaussianTubeBudget (geometry : GaussianTubeGeometry) (i : ℕ) : ℝ :=
  geometry.overlapMultiplicity i * geometry.weightedTangentialSize i /
    (geometry.normalRadius i * geometry.normalJacobianLower i)

theorem gaussianTubeBudget_nonneg (geometry : GaussianTubeGeometry) (i : ℕ) :
    0 ≤ gaussianTubeBudget geometry i := by
  apply div_nonneg
  · exact mul_nonneg (geometry.overlapMultiplicity_nonneg i)
      (geometry.weightedTangentialSize_nonneg i)
  · exact (mul_pos (geometry.normalRadius_pos i)
      (geometry.normalJacobianLower_pos i)).le

/-- A verifiable geometric certificate: the normalized chart envelope is
bounded by the tube budget, and the latter is summable.  This is intentionally
different data from directly postulating summability of `chartEnvelopeMass`. -/
structure GaussianTubeCertificate (family : IntrinsicCleanChartFamily mu)
    (geometry : GaussianTubeGeometry) where
  chart_envelope_le_budget : ∀ i,
    chartEnvelopeMass family i ≤ gaussianTubeBudget geometry i
  budget_summable : Summable (gaussianTubeBudget geometry)

/-- A concrete, checkable sufficient condition for the intrinsic tube budget.
`depth` is an exhaustion coordinate of a nonproper fibre.  The required
growth condition is not a sum over chart envelopes: it says the geometric
budget itself has Gaussian/exponential decay along the exhaustion. -/
structure ExponentialGaussianExhaustion (geometry : GaussianTubeGeometry) where
  depth : ℕ → ℝ
  depth_dominates_index : ∀ i : ℕ, (i : ℝ) ≤ depth i
  decay : ℝ
  decay_pos : 0 < decay
  amplitude : ℝ
  amplitude_nonneg : 0 ≤ amplitude
  budget_le_exponential : ∀ i : ℕ,
    gaussianTubeBudget geometry i ≤ amplitude * Real.exp (-decay * depth i)

/-- A directly checkable positive regime for the intrinsic tube budget.  In
contrast to `ExponentialGaussianExhaustion`, it does not postulate a bound on
the already-composed budget.  Its hypotheses are stated separately in the
four geometric factors: uniform normal radius, uniform normal-Jacobian lower
bound, tube-overlap bound, and exponential decay of the Gaussian-weighted
tangential size along a proper exhaustion. -/
structure UniformTubeGeometryRegime (geometry : GaussianTubeGeometry) where
  depth : ℕ → ℝ
  depth_dominates_index : ∀ i : ℕ, (i : ℝ) ≤ depth i
  decay : ℝ
  decay_pos : 0 < decay
  radius_floor : ℝ
  radius_floor_pos : 0 < radius_floor
  jacobian_floor : ℝ
  jacobian_floor_pos : 0 < jacobian_floor
  overlap_ceiling : ℝ
  overlap_ceiling_nonneg : 0 ≤ overlap_ceiling
  tangential_amplitude : ℝ
  tangential_amplitude_nonneg : 0 ≤ tangential_amplitude
  radius_floor_le : ∀ i, radius_floor ≤ geometry.normalRadius i
  jacobian_floor_le : ∀ i, jacobian_floor ≤ geometry.normalJacobianLower i
  overlap_le : ∀ i, geometry.overlapMultiplicity i ≤ overlap_ceiling
  tangential_le : ∀ i,
    geometry.weightedTangentialSize i ≤
      tangential_amplitude * Real.exp (-decay * depth i)

/-- The amplitude induced by the factorwise geometric regime. -/
def uniformTubeRegimeAmplitude {geometry : GaussianTubeGeometry}
    (regime : UniformTubeGeometryRegime geometry) : ℝ :=
  regime.overlap_ceiling * regime.tangential_amplitude /
    (regime.radius_floor * regime.jacobian_floor)

theorem uniformTubeRegimeAmplitude_nonneg {geometry : GaussianTubeGeometry}
    (regime : UniformTubeGeometryRegime geometry) :
    0 ≤ uniformTubeRegimeAmplitude regime := by
  unfold uniformTubeRegimeAmplitude
  exact div_nonneg (mul_nonneg regime.overlap_ceiling_nonneg regime.tangential_amplitude_nonneg)
    (mul_pos regime.radius_floor_pos regime.jacobian_floor_pos).le

/-- The four factorwise geometric estimates imply an exponential bound for
the composed tube budget.  This is the non-tautological bridge: no chart
envelope and no budget summability is assumed here. -/
theorem uniformTubeRegime_budget_bound {geometry : GaussianTubeGeometry}
    (regime : UniformTubeGeometryRegime geometry) (i : ℕ) :
    gaussianTubeBudget geometry i ≤
      uniformTubeRegimeAmplitude regime * Real.exp (-regime.decay * regime.depth i) := by
  have hden_lower : regime.radius_floor * regime.jacobian_floor ≤
      geometry.normalRadius i * geometry.normalJacobianLower i :=
    mul_le_mul (regime.radius_floor_le i) (regime.jacobian_floor_le i)
      regime.jacobian_floor_pos.le (geometry.normalRadius_pos i).le
  have hden_pos : 0 < regime.radius_floor * regime.jacobian_floor :=
    mul_pos regime.radius_floor_pos regime.jacobian_floor_pos
  have hleft : 0 ≤ geometry.overlapMultiplicity i * geometry.weightedTangentialSize i :=
    mul_nonneg (geometry.overlapMultiplicity_nonneg i) (geometry.weightedTangentialSize_nonneg i)
  have hnum : geometry.overlapMultiplicity i * geometry.weightedTangentialSize i ≤
      regime.overlap_ceiling *
        (regime.tangential_amplitude * Real.exp (-regime.decay * regime.depth i)) := by
    calc
      geometry.overlapMultiplicity i * geometry.weightedTangentialSize i ≤
          regime.overlap_ceiling * geometry.weightedTangentialSize i :=
        mul_le_mul_of_nonneg_right (regime.overlap_le i)
          (geometry.weightedTangentialSize_nonneg i)
      _ ≤ regime.overlap_ceiling *
          (regime.tangential_amplitude * Real.exp (-regime.decay * regime.depth i)) :=
        mul_le_mul_of_nonneg_left (regime.tangential_le i)
          regime.overlap_ceiling_nonneg
  unfold gaussianTubeBudget uniformTubeRegimeAmplitude
  calc
    geometry.overlapMultiplicity i * geometry.weightedTangentialSize i /
        (geometry.normalRadius i * geometry.normalJacobianLower i) ≤
      geometry.overlapMultiplicity i * geometry.weightedTangentialSize i /
        (regime.radius_floor * regime.jacobian_floor) :=
      div_le_div_of_nonneg_left hleft hden_pos hden_lower
    _ ≤ (regime.overlap_ceiling *
        (regime.tangential_amplitude * Real.exp (-regime.decay * regime.depth i))) /
        (regime.radius_floor * regime.jacobian_floor) :=
      div_le_div_of_nonneg_right hnum hden_pos.le
    _ = (regime.overlap_ceiling * regime.tangential_amplitude /
        (regime.radius_floor * regime.jacobian_floor)) *
        Real.exp (-regime.decay * regime.depth i) := by ring

/-- Convert factorwise tube geometry into the exponential exhaustion used by
the countable posterior selector. -/
def UniformTubeGeometryRegime.toExponentialGaussianExhaustion
    {geometry : GaussianTubeGeometry}
    (regime : UniformTubeGeometryRegime geometry) : ExponentialGaussianExhaustion geometry where
  depth := regime.depth
  depth_dominates_index := regime.depth_dominates_index
  decay := regime.decay
  decay_pos := regime.decay_pos
  amplitude := uniformTubeRegimeAmplitude regime
  amplitude_nonneg := uniformTubeRegimeAmplitude_nonneg regime
  budget_le_exponential := uniformTubeRegime_budget_bound regime

/-- Gaussian/exponential decay along a proper chart exhaustion makes the
intrinsic tube complexity summable.  This discharges the countable tail by a
specific rate and supplies the constants needed by the posterior selector. -/
theorem gaussianTubeBudget_summable_of_exponentialExhaustion
    (geometry : GaussianTubeGeometry)
    (exhaustion : ExponentialGaussianExhaustion geometry) :
    Summable (gaussianTubeBudget geometry) := by
  have hdecay : -exhaustion.decay < 0 := neg_lt_zero.mpr exhaustion.decay_pos
  have hGaussian : Summable (fun i : ℕ ↦
      Real.exp ((-exhaustion.decay) * exhaustion.depth i)) := by
    exact Real.summable_exp_nat_mul_of_ge hdecay exhaustion.depth_dominates_index
  have hScaled : Summable (fun i : ℕ ↦
      exhaustion.amplitude * Real.exp ((-exhaustion.decay) * exhaustion.depth i)) :=
    hGaussian.mul_left exhaustion.amplitude
  refine hScaled.of_nonneg_of_le (gaussianTubeBudget_nonneg geometry) ?_
  intro i
  simpa only [neg_mul] using exhaustion.budget_le_exponential i

/-- Build the certificate required by the posterior selector from a local
tube estimate and a proper Gaussian/exponential exhaustion. -/
theorem GaussianTubeCertificate.ofExponentialExhaustion
    (family : IntrinsicCleanChartFamily mu) (geometry : GaussianTubeGeometry)
    (chart_envelope_le_budget : ∀ i,
      chartEnvelopeMass family i ≤ gaussianTubeBudget geometry i)
    (exhaustion : ExponentialGaussianExhaustion geometry) :
    GaussianTubeCertificate family geometry where
  chart_envelope_le_budget := chart_envelope_le_budget
  budget_summable := gaussianTubeBudget_summable_of_exponentialExhaustion geometry exhaustion

/-- Positive P1 interface with no primitive budget summability: the caller
supplies only factorwise geometric bounds, and the certificate is derived. -/
theorem GaussianTubeCertificate.ofUniformTubeGeometryRegime
    (family : IntrinsicCleanChartFamily mu) (geometry : GaussianTubeGeometry)
    (chart_envelope_le_budget : ∀ i,
      chartEnvelopeMass family i ≤ gaussianTubeBudget geometry i)
    (regime : UniformTubeGeometryRegime geometry) :
    GaussianTubeCertificate family geometry :=
  GaussianTubeCertificate.ofExponentialExhaustion family geometry chart_envelope_le_budget
    regime.toExponentialGaussianExhaustion

theorem chartEnvelopeMass_nonneg
    (family : IntrinsicCleanChartFamily mu) (i : ℕ) :
    0 ≤ chartEnvelopeMass family i := by
  exact integral_nonneg_of_ae (ae_of_all mu (family.envelope_nonneg i))

/-- A local-to-global envelope bridge.  Instead of postulating an integrated
chart bound, an analytic tube calculation may supply a single integrable
reference density and a pointwise estimate by the factorwise tube budget.
The reference density has mass at most one, so it cannot hide a new
chart-indexed summability assumption. -/
structure PointwiseGaussianEnvelope
    (family : IntrinsicCleanChartFamily mu) (geometry : GaussianTubeGeometry) where
  referenceDensity : X → ℝ
  reference_nonneg : ∀ x, 0 ≤ referenceDensity x
  reference_integrable : Integrable referenceDensity mu
  reference_mass_le_one : ∫ x, referenceDensity x ∂mu ≤ 1
  envelope_le_budget_density : ∀ i x,
    family.envelope i x ≤ gaussianTubeBudget geometry i * referenceDensity x

/-- A pointwise tube-envelope calculation implies the integrated chart bound
used by the countable posterior selector. -/
theorem PointwiseGaussianEnvelope.chartEnvelopeMass_le_budget
    (family : IntrinsicCleanChartFamily mu) (geometry : GaussianTubeGeometry)
    (envelope : PointwiseGaussianEnvelope family geometry) (i : ℕ) :
    chartEnvelopeMass family i ≤ gaussianTubeBudget geometry i := by
  have hbudget : 0 ≤ gaussianTubeBudget geometry i :=
    gaussianTubeBudget_nonneg geometry i
  have hright : Integrable (fun x =>
      gaussianTubeBudget geometry i * envelope.referenceDensity x) mu :=
    envelope.reference_integrable.const_mul _
  unfold chartEnvelopeMass
  calc
    (∫ x, family.envelope i x ∂mu) ≤
        ∫ x, gaussianTubeBudget geometry i * envelope.referenceDensity x ∂mu :=
      integral_mono (family.envelope_integrable i) hright
        (envelope.envelope_le_budget_density i)
    _ = gaussianTubeBudget geometry i *
        (∫ x, envelope.referenceDensity x ∂mu) := integral_const_mul _ _
    _ ≤ gaussianTubeBudget geometry i * 1 :=
      mul_le_mul_of_nonneg_left envelope.reference_mass_le_one hbudget
    _ = gaussianTubeBudget geometry i := mul_one _

/-- The factorwise uniform geometry theorem can now consume a *pointwise*
local likelihood estimate, rather than a caller-supplied integrated chart
majorant.  The remaining nonlinear work is precisely to establish this
pointwise estimate from normal-coordinate geometry. -/
theorem GaussianTubeCertificate.ofPointwiseGaussianEnvelopeAndUniformRegime
    (family : IntrinsicCleanChartFamily mu) (geometry : GaussianTubeGeometry)
    (envelope : PointwiseGaussianEnvelope family geometry)
    (regime : UniformTubeGeometryRegime geometry) :
    GaussianTubeCertificate family geometry :=
  GaussianTubeCertificate.ofUniformTubeGeometryRegime family geometry
    (envelope.chartEnvelopeMass_le_budget family geometry) regime

/-- The geometric certificate derives the simultaneous Tannery majorant.  It
is the exact point where a tube calculation enters the countable posterior
argument. -/
theorem summable_chartEnvelopeMass_of_gaussianTubeCertificate
    (family : IntrinsicCleanChartFamily mu) (geometry : GaussianTubeGeometry)
    (certificate : GaussianTubeCertificate family geometry) :
    Summable (chartEnvelopeMass family) := by
  exact certificate.budget_summable.of_nonneg_of_le
    (chartEnvelopeMass_nonneg family)
    certificate.chart_envelope_le_budget

/-- Convert the geometric family to the existing clean-chart theorem only
after the budget theorem has derived the needed summability. -/
def IntrinsicCleanChartFamily.toCountableCleanChartFamily
    (family : IntrinsicCleanChartFamily mu) (geometry : GaussianTubeGeometry)
    (certificate : GaussianTubeCertificate family geometry) :
    CountableCleanChartFamily (I := ℕ) mu where
  minimumCodimension := family.minimumCodimension
  codimension := family.codimension
  minimum_le := family.minimum_le
  minimum_attained := family.minimum_attained
  profile := family.profile
  limitingProfile := family.limitingProfile
  envelope := family.envelope
  profile_measurable := family.profile_measurable
  envelope_integrable := family.envelope_integrable
  envelope_nonneg := family.envelope_nonneg
  profile_le_envelope := family.profile_le_envelope
  profile_tendsto := family.profile_tendsto
  coefficient_pos := family.coefficient_pos
  envelopeMass_summable :=
    summable_chartEnvelopeMass_of_gaussianTubeCertificate family geometry certificate

/-- A positive-noise localized contribution is nonnegative because it is a
Gaussian-power factor times an integral of a nonnegative local likelihood.
This is the probability-mass invariant required by the law-level bridge. -/
theorem localizedContribution_nonneg
    (family : IntrinsicCleanChartFamily mu) (geometry : GaussianTubeGeometry)
    (certificate : GaussianTubeCertificate family geometry)
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) (i : ℕ) :
    0 ≤ localizedContribution
      (family.toCountableCleanChartFamily geometry certificate) epsilon i := by
  unfold localizedContribution
  apply mul_nonneg (pow_nonneg hepsilon _)
  exact integral_nonneg_of_ae <| ae_of_all mu
    (family.profile_nonneg epsilon i)

/-- Positive P1 bridge: intrinsic Gaussian tube data supplies the countable
posterior selector without taking a chart-majorant as a primitive hypothesis.
The remaining analytic work is to construct `GaussianTubeCertificate` for a
class of nonlinear fibres from Euclidean tube estimates. -/
theorem posteriorWeight_tendsto_selectedWeight_of_gaussianTubeCertificate
    (family : IntrinsicCleanChartFamily mu) (geometry : GaussianTubeGeometry)
    (certificate : GaussianTubeCertificate family geometry) (i : ℕ) :
    Tendsto
      (fun epsilon : ℝ ↦ posteriorWeight
        (localizedContribution
          (family.toCountableCleanChartFamily geometry certificate)) epsilon i)
      (𝓝[>] (0 : ℝ))
      (𝓝 (selectedWeight
        (toCountableStratifiedData
          (family.toCountableCleanChartFamily geometry certificate)) i)) := by
  exact posteriorWeight_tendsto_selectedWeight
    (family.toCountableCleanChartFamily geometry certificate) i

end

end VPSP.P1IntrinsicTubeBudget

#print axioms VPSP.P1IntrinsicTubeBudget.gaussianTubeBudget_nonneg
#print axioms VPSP.P1IntrinsicTubeBudget.gaussianTubeBudget_summable_of_exponentialExhaustion
#print axioms VPSP.P1IntrinsicTubeBudget.uniformTubeRegime_budget_bound
#print axioms VPSP.P1IntrinsicTubeBudget.GaussianTubeCertificate.ofUniformTubeGeometryRegime
#print axioms VPSP.P1IntrinsicTubeBudget.PointwiseGaussianEnvelope.chartEnvelopeMass_le_budget
#print axioms VPSP.P1IntrinsicTubeBudget.GaussianTubeCertificate.ofPointwiseGaussianEnvelopeAndUniformRegime
#print axioms VPSP.P1IntrinsicTubeBudget.summable_chartEnvelopeMass_of_gaussianTubeCertificate
#print axioms VPSP.P1IntrinsicTubeBudget.localizedContribution_nonneg
#print axioms VPSP.P1IntrinsicTubeBudget.posteriorWeight_tendsto_selectedWeight_of_gaussianTubeCertificate
