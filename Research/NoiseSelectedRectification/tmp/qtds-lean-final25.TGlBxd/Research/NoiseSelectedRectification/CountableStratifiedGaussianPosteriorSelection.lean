import Mathlib.Analysis.Normed.Group.Tannery
import Research.NoiseSelectedRectification.FiniteStratifiedGaussianPosteriorSelection
import Research.NoiseSelectedRectification.RadialTwistCountableRegularBranchQuotient
import Research.NoiseSelectedRectification.RadialTwistMidpointRegularLocalFamily

/-!
# Countable stratified Gaussian posterior selection

This file isolates the analytic selection layer shared by finite stratified
Gaussian asymptotics and countable regular-branch quotients.  Geometry is not
hidden in the statement: the caller must already have identified the
codimension, the positive leading coefficient, the branchwise asymptotic, and
one summable majorant which is uniform at small noise.

The conclusion is the precise countable analogue of finite codimension
selection.  The minimum codimension carries asymptotically all normalized
mass, and each surviving stratum receives its leading coefficient divided by
the total leading coefficient.  Controlled branchwise remainders are allowed,
but only together with a summable uniform remainder bound.

This is an assembly theorem.  It does not prove Morse--Bott charts, coarea
asymptotics, geometric completeness of a branch enumeration, or the required
uniform majorant for a concrete model.  The final theorem reuses the existing
Tannery spike to record why pointwise asymptotics without tightness are
insufficient.
-/

namespace VPSP.CountableStratifiedGaussianPosteriorSelection

open Filter Topology
open scoped BigOperators
open VPSP.RadialTwistCountableRegularBranchQuotient

noncomputable section

/-- Countable leading-order stratum data after geometric localization.  The
summability hypothesis is the finite-total-leading-mass condition required for
a probability mixture. -/
structure CountableStratifiedData (ι : Type*) [Countable ι] where
  minimumCodimension : ℕ
  codimension : ι → ℕ
  coefficient : ι → ℝ
  minimum_le : ∀ i, minimumCodimension ≤ codimension i
  minimum_attained : ∃ i, codimension i = minimumCodimension
  coefficient_pos : ∀ i, 0 < coefficient i
  leading_summable : Summable (fun i =>
    if codimension i = minimumCodimension then coefficient i else 0)

variable {ι A : Type*} [Countable ι]

/-- Exact relative Gaussian-power contribution after cancelling the common
minimum-codimension power. -/
def relativeContribution (data : CountableStratifiedData ι)
    (ε : ℝ) (i : ι) : ℝ :=
  data.coefficient i * ε ^ (data.codimension i - data.minimumCodimension)

def relativeTotal (data : CountableStratifiedData ι) (ε : ℝ) : ℝ :=
  ∑' i, relativeContribution data ε i

/-- The finite positive coefficient sum on the minimum-codimension layer. -/
def leadingCoefficient (data : CountableStratifiedData ι) : ℝ :=
  ∑' i, if data.codimension i = data.minimumCodimension then
    data.coefficient i else 0

def selectedWeight (data : CountableStratifiedData ι) (i : ι) : ℝ :=
  if data.codimension i = data.minimumCodimension then
    data.coefficient i / leadingCoefficient data else 0

def posteriorWeight (contribution : A → ι → ℝ) (a : A) (i : ι) : ℝ :=
  contribution a i / ∑' j, contribution a j

def minimumLayerPosteriorMass
    (data : CountableStratifiedData ι) (contribution : A → ι → ℝ)
    (a : A) : ℝ :=
  (∑' i, if data.codimension i = data.minimumCodimension then
      contribution a i else 0) /
    ∑' i, contribution a i

def higherLayerPosteriorMass
    (data : CountableStratifiedData ι) (contribution : A → ι → ℝ)
    (a : A) : ℝ :=
  (∑' i, if data.codimension i = data.minimumCodimension then
      0 else contribution a i) /
    ∑' i, contribution a i

theorem summable_leadingTerm (data : CountableStratifiedData ι) :
    Summable (fun i => if data.codimension i = data.minimumCodimension then
      data.coefficient i else 0) :=
  data.leading_summable

theorem leadingCoefficient_pos (data : CountableStratifiedData ι) :
    0 < leadingCoefficient data := by
  obtain ⟨i, hi⟩ := data.minimum_attained
  exact (summable_leadingTerm data).tsum_pos
    (fun j => by
      split_ifs
      · exact (data.coefficient_pos j).le
      · exact le_rfl)
    i (by simp [hi, data.coefficient_pos i])

theorem summable_selectedWeight (data : CountableStratifiedData ι) :
    Summable (selectedWeight data) := by
  have hfun : selectedWeight data = fun i =>
      (if data.codimension i = data.minimumCodimension then
        data.coefficient i else 0) / leadingCoefficient data := by
    funext i
    by_cases hi : data.codimension i = data.minimumCodimension <;>
      simp [selectedWeight, hi]
  rw [hfun]
  exact (summable_leadingTerm data).div_const _

/-- The limiting coefficient mixture has total mass one. -/
theorem tsum_selectedWeight (data : CountableStratifiedData ι) :
    ∑' i, selectedWeight data i = 1 := by
  have hfun : selectedWeight data = fun i =>
      (if data.codimension i = data.minimumCodimension then
        data.coefficient i else 0) / leadingCoefficient data := by
    funext i
    by_cases hi : data.codimension i = data.minimumCodimension <;>
      simp [selectedWeight, hi]
  rw [hfun, tsum_div_const]
  exact div_self (ne_of_gt (leadingCoefficient_pos data))

theorem relativeContribution_tendsto
    (data : CountableStratifiedData ι) (i : ι) :
    Tendsto (fun ε : ℝ => relativeContribution data ε i)
      (𝓝[>] (0 : ℝ))
      (𝓝 (if data.codimension i = data.minimumCodimension then
        data.coefficient i else 0)) := by
  by_cases hi : data.codimension i = data.minimumCodimension
  · simp [relativeContribution, hi]
  · have hlt : data.minimumCodimension < data.codimension i :=
      lt_of_le_of_ne (data.minimum_le i) (Ne.symm hi)
    have hsub : 0 < data.codimension i - data.minimumCodimension :=
      Nat.sub_pos_of_lt hlt
    have hpow :
        Tendsto
          (fun ε : ℝ => ε ^ (data.codimension i - data.minimumCodimension))
          (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have hfull :
          Tendsto
            (fun ε : ℝ => ε ^ (data.codimension i - data.minimumCodimension))
            (𝓝 (0 : ℝ))
            (𝓝 ((0 : ℝ) ^ (data.codimension i - data.minimumCodimension))) :=
        continuousAt_id.pow (data.codimension i - data.minimumCodimension)
      simpa only [nhdsWithin, zero_pow hsub.ne'] using
        hfull.mono_left inf_le_left
    simpa [relativeContribution, hi] using
      (tendsto_const_nhds.mul hpow :
        Tendsto
          (fun ε : ℝ => data.coefficient i *
            ε ^ (data.codimension i - data.minimumCodimension))
          (𝓝[>] (0 : ℝ)) (𝓝 (data.coefficient i * 0)))

/-- The exact Gaussian powers have the coefficient sequence itself as a
uniform summable majorant on `0 < epsilon < 1`. -/
theorem eventually_relativeContribution_norm_le_coefficient
    (data : CountableStratifiedData ι) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
      ‖relativeContribution data ε i‖ ≤ data.coefficient i := by
  have hlt : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 :=
    Filter.Eventually.filter_mono inf_le_left
      (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [self_mem_nhdsWithin, hlt] with ε hε hε1
  intro i
  have hpow_nonneg :
      0 ≤ ε ^ (data.codimension i - data.minimumCodimension) :=
    pow_nonneg hε.le _
  have hpow_le :
      ε ^ (data.codimension i - data.minimumCodimension) ≤ 1 := by
    exact pow_le_one₀ hε.le hε1.le
  rw [relativeContribution, norm_mul, Real.norm_eq_abs,
    abs_of_pos (data.coefficient_pos i), Real.norm_eq_abs,
    abs_of_nonneg hpow_nonneg]
  exact mul_le_of_le_one_right (data.coefficient_pos i).le hpow_le

theorem relativeTotal_tendsto_leadingCoefficient
    (data : CountableStratifiedData ι)
    (hcoefficient : Summable data.coefficient) :
    Tendsto (relativeTotal data) (𝓝[>] (0 : ℝ))
      (𝓝 (leadingCoefficient data)) := by
  change Tendsto
    (fun ε : ℝ => ∑' i, relativeContribution data ε i)
    (𝓝[>] (0 : ℝ))
    (𝓝 (∑' i, if data.codimension i = data.minimumCodimension then
      data.coefficient i else 0))
  exact
    tendsto_tsum_of_dominated_convergence hcoefficient
      (relativeContribution_tendsto data)
      (eventually_relativeContribution_norm_le_coefficient data)

/-! ## General Tannery selection interface -/

/-- Countable minimum-codimension selection for already-localized branch
contributions.  This is the common analytic gate used by exact powers,
controlled remainders, and concrete countable phase enumerations. -/
theorem posteriorWeight_tendsto_selectedWeight_of_tannery
    {l : Filter A} (data : CountableStratifiedData ι)
    (contribution : A → ι → ℝ) (majorant : ι → ℝ)
    (hmajorant : Summable majorant)
    (hbranch : ∀ i, Tendsto (fun a => contribution a i) l
      (𝓝 (if data.codimension i = data.minimumCodimension then
        data.coefficient i else 0)))
    (hdom : ∀ᶠ a in l, ∀ i, ‖contribution a i‖ ≤ majorant i)
    (i : ι) :
    Tendsto (fun a => posteriorWeight contribution a i) l
      (𝓝 (selectedWeight data i)) := by
  have htotal :
      Tendsto (fun a => ∑' j, contribution a j) l
        (𝓝 (leadingCoefficient data)) := by
    simpa [leadingCoefficient] using
      tendsto_tsum_of_dominated_convergence hmajorant hbranch hdom
  have hquotient := (hbranch i).div htotal
    (ne_of_gt (leadingCoefficient_pos data))
  change Tendsto
    ((fun a => contribution a i) / fun a => ∑' j, contribution a j) l
    (𝓝 (selectedWeight data i))
  by_cases hi : data.codimension i = data.minimumCodimension
  · simpa [posteriorWeight, selectedWeight, hi] using hquotient
  · simpa [posteriorWeight, selectedWeight, hi] using hquotient

/-- Under the same Tannery gate, the total normalized mass of all and only
minimum-codimension strata converges to one. -/
theorem minimumLayerPosteriorMass_tendsto_one_of_tannery
    {l : Filter A} (data : CountableStratifiedData ι)
    (contribution : A → ι → ℝ) (majorant : ι → ℝ)
    (hmajorant : Summable majorant)
    (hbranch : ∀ i, Tendsto (fun a => contribution a i) l
      (𝓝 (if data.codimension i = data.minimumCodimension then
        data.coefficient i else 0)))
    (hdom : ∀ᶠ a in l, ∀ i, ‖contribution a i‖ ≤ majorant i) :
    Tendsto (minimumLayerPosteriorMass data contribution) l (𝓝 (1 : ℝ)) := by
  let minimumContribution : A → ι → ℝ := fun a i =>
    if data.codimension i = data.minimumCodimension then contribution a i else 0
  have hminimumBranch : ∀ i,
      Tendsto (fun a => minimumContribution a i) l
        (𝓝 (if data.codimension i = data.minimumCodimension then
          data.coefficient i else 0)) := by
    intro i
    by_cases hi : data.codimension i = data.minimumCodimension
    · simpa [minimumContribution, hi] using hbranch i
    · simpa [minimumContribution, hi] using
        (tendsto_const_nhds : Tendsto (fun _a : A => (0 : ℝ)) l (𝓝 0))
  have hminimumDom : ∀ᶠ a in l, ∀ i,
      ‖minimumContribution a i‖ ≤ majorant i := by
    filter_upwards [hdom] with a ha
    intro i
    by_cases hi : data.codimension i = data.minimumCodimension
    · simpa [minimumContribution, hi] using ha i
    · simpa [minimumContribution, hi] using
        (norm_nonneg (contribution a i)).trans (ha i)
  have hminimum :
      Tendsto (fun a => ∑' i, minimumContribution a i) l
        (𝓝 (leadingCoefficient data)) := by
    simpa [leadingCoefficient] using
      tendsto_tsum_of_dominated_convergence hmajorant hminimumBranch hminimumDom
  have htotal :
      Tendsto (fun a => ∑' i, contribution a i) l
        (𝓝 (leadingCoefficient data)) := by
    simpa [leadingCoefficient] using
      tendsto_tsum_of_dominated_convergence hmajorant hbranch hdom
  change Tendsto
    ((fun a => ∑' i, if data.codimension i = data.minimumCodimension then
        contribution a i else 0) /
      fun a => ∑' i, contribution a i) l (𝓝 (1 : ℝ))
  simpa [minimumContribution, ne_of_gt (leadingCoefficient_pos data)] using
    hminimum.div htotal (ne_of_gt (leadingCoefficient_pos data))

/-- Equivalently, the normalized aggregate of every strictly
higher-codimension stratum vanishes. -/
theorem higherLayerPosteriorMass_tendsto_zero_of_tannery
    {l : Filter A} (data : CountableStratifiedData ι)
    (contribution : A → ι → ℝ) (majorant : ι → ℝ)
    (hmajorant : Summable majorant)
    (hbranch : ∀ i, Tendsto (fun a => contribution a i) l
      (𝓝 (if data.codimension i = data.minimumCodimension then
        data.coefficient i else 0)))
    (hdom : ∀ᶠ a in l, ∀ i, ‖contribution a i‖ ≤ majorant i) :
    Tendsto (higherLayerPosteriorMass data contribution) l (𝓝 (0 : ℝ)) := by
  let higherContribution : A → ι → ℝ := fun a i =>
    if data.codimension i = data.minimumCodimension then 0 else contribution a i
  have hhigherBranch : ∀ i,
      Tendsto (fun a => higherContribution a i) l (𝓝 (0 : ℝ)) := by
    intro i
    by_cases hi : data.codimension i = data.minimumCodimension
    · simpa [higherContribution, hi] using
        (tendsto_const_nhds : Tendsto (fun _a : A => (0 : ℝ)) l (𝓝 0))
    · simpa [higherContribution, hi] using hbranch i
  have hhigherDom : ∀ᶠ a in l, ∀ i,
      ‖higherContribution a i‖ ≤ majorant i := by
    filter_upwards [hdom] with a ha
    intro i
    by_cases hi : data.codimension i = data.minimumCodimension
    · simpa [higherContribution, hi] using
        (norm_nonneg (contribution a i)).trans (ha i)
    · simpa [higherContribution, hi] using ha i
  have hhigher :
      Tendsto (fun a => ∑' i, higherContribution a i) l (𝓝 (0 : ℝ)) := by
    simpa using
      tendsto_tsum_of_dominated_convergence hmajorant hhigherBranch hhigherDom
  have htotal :
      Tendsto (fun a => ∑' i, contribution a i) l
        (𝓝 (leadingCoefficient data)) := by
    simpa [leadingCoefficient] using
      tendsto_tsum_of_dominated_convergence hmajorant hbranch hdom
  change Tendsto
    ((fun a => ∑' i, if data.codimension i = data.minimumCodimension then
        0 else contribution a i) /
      fun a => ∑' i, contribution a i) l (𝓝 (0 : ℝ))
  simpa [higherContribution] using
    hhigher.div htotal (ne_of_gt (leadingCoefficient_pos data))

/-- Exact Gaussian powers satisfy the countable selection law without any
extra analytic hypothesis beyond summability of their coefficients. -/
theorem exactPosteriorWeight_tendsto_selectedWeight
    (data : CountableStratifiedData ι)
    (hcoefficient : Summable data.coefficient) (i : ι) :
    Tendsto
      (fun ε : ℝ => relativeContribution data ε i / relativeTotal data ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (selectedWeight data i)) := by
  simpa [posteriorWeight, relativeTotal] using
    posteriorWeight_tendsto_selectedWeight_of_tannery data
      (relativeContribution data) data.coefficient hcoefficient
      (relativeContribution_tendsto data)
      (eventually_relativeContribution_norm_le_coefficient data) i

theorem exactMinimumLayerPosteriorMass_tendsto_one
    (data : CountableStratifiedData ι)
    (hcoefficient : Summable data.coefficient) :
    Tendsto
      (minimumLayerPosteriorMass data (relativeContribution data))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) :=
  minimumLayerPosteriorMass_tendsto_one_of_tannery data
    (relativeContribution data) data.coefficient hcoefficient
    (relativeContribution_tendsto data)
    (eventually_relativeContribution_norm_le_coefficient data)

/-! ## Compatibility with the finite theorem -/

/-- A finite stratified family is a countable family with an automatically
summable minimum layer.  The ambient-dimensional common power has already
been cancelled in both interfaces. -/
def ofFiniteStratifiedData {ι : Type*} [Fintype ι]
    (data :
      VPSP.FiniteStratifiedGaussianPosteriorSelection.FiniteStratifiedData ι) :
    CountableStratifiedData ι where
  minimumCodimension := data.minimumCodimension
  codimension := data.codimension
  coefficient := data.coefficient
  minimum_le := data.minimum_le
  minimum_attained := data.minimum_attained
  coefficient_pos := data.coefficient_pos
  leading_summable := by
    classical
    exact summable_of_hasFiniteSupport (Set.toFinite _)

theorem leadingCoefficient_ofFiniteStratifiedData
    {ι : Type*} [Fintype ι]
    (data :
      VPSP.FiniteStratifiedGaussianPosteriorSelection.FiniteStratifiedData ι) :
    leadingCoefficient (ofFiniteStratifiedData data) =
      VPSP.FiniteStratifiedGaussianPosteriorSelection.leadingCoefficient data := by
  simp [leadingCoefficient, ofFiniteStratifiedData,
    VPSP.FiniteStratifiedGaussianPosteriorSelection.leadingCoefficient]

theorem selectedWeight_ofFiniteStratifiedData
    {ι : Type*} [Fintype ι]
    (data :
      VPSP.FiniteStratifiedGaussianPosteriorSelection.FiniteStratifiedData ι)
    (i : ι) :
    selectedWeight (ofFiniteStratifiedData data) i =
      VPSP.FiniteStratifiedGaussianPosteriorSelection.selectedWeight data i := by
  rw [selectedWeight,
    VPSP.FiniteStratifiedGaussianPosteriorSelection.selectedWeight,
    leadingCoefficient_ofFiniteStratifiedData]
  simp [ofFiniteStratifiedData]

/-! ## Controlled remainder interface -/

/-- A branchwise asymptotic remainder is safe for countable selection only
when it converges to zero branchwise and admits one summable uniform bound.
The theorem then constructs the shared Tannery majorant explicitly. -/
theorem posteriorWeight_tendsto_selectedWeight_of_controlled_remainder
    {l : Filter A} (data : CountableStratifiedData ι)
    (base : A → ι → ℝ) (remainder : A → ι → ℝ)
    (remainderBound : ι → ℝ)
    (hcoefficient : Summable data.coefficient)
    (hbase : ∀ i, Tendsto (fun a => base a i) l
      (𝓝 (if data.codimension i = data.minimumCodimension then
        data.coefficient i else 0)))
    (hbaseDom : ∀ᶠ a in l, ∀ i, ‖base a i‖ ≤ data.coefficient i)
    (hremainder : ∀ i, Tendsto (fun a => remainder a i) l (𝓝 0))
    (hremainderBound : Summable remainderBound)
    (hremainderDom : ∀ᶠ a in l, ∀ i,
      ‖remainder a i‖ ≤ remainderBound i)
    (i : ι) :
    Tendsto
      (fun a => posteriorWeight (fun a i => base a i + remainder a i) a i)
      l (𝓝 (selectedWeight data i)) := by
  have hmajorant : Summable (fun i => data.coefficient i + remainderBound i) :=
    hcoefficient.add hremainderBound
  have hbranch : ∀ j,
      Tendsto (fun a => base a j + remainder a j) l
        (𝓝 (if data.codimension j = data.minimumCodimension then
          data.coefficient j else 0)) := by
    intro j
    simpa using (hbase j).add (hremainder j)
  have hdom : ∀ᶠ a in l, ∀ j,
      ‖base a j + remainder a j‖ ≤
        data.coefficient j + remainderBound j := by
    filter_upwards [hbaseDom, hremainderDom] with a hba hra
    intro j
    exact (norm_add_le _ _).trans (add_le_add (hba j) (hra j))
  exact posteriorWeight_tendsto_selectedWeight_of_tannery data
    (fun a i => base a i + remainder a i)
    (fun i => data.coefficient i + remainderBound i)
    hmajorant hbranch hdom i

/-! ## Banach-valued posterior observables -/

/-- Posterior barycenter of a branch observable.  The scalar denominator and
the weighted vector numerator remain visibly separate, so neither convergence
statement is hidden in a quotient hypothesis. -/
def posteriorBarycenter
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (contribution : A → ι → ℝ) (observable : A → ι → E) (a : A) : E :=
  (∑' i, contribution a i)⁻¹ •
    ∑' i, contribution a i • observable a i

/-- Coefficient-weighted limiting mixture on the minimum-codimension layer. -/
def selectedBarycenter
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (data : CountableStratifiedData ι) (observable : ι → E) : E :=
  (leadingCoefficient data)⁻¹ •
    ∑' i, (if data.codimension i = data.minimumCodimension then
      data.coefficient i else 0) • observable i

/-- **Countable Banach-valued posterior mixture.**  Branch observables may
vary with the approximation parameter.  The hypotheses expose separately:

* scalar branch localization and its summable Tannery majorant;
* branchwise observable convergence;
* a summable norm majorant for the weighted observable numerator.

No convergence of the final quotient is assumed. -/
theorem posteriorBarycenter_tendsto_selectedBarycenter_of_tannery
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {l : Filter A} (data : CountableStratifiedData ι)
    (contribution : A → ι → ℝ) (observable : A → ι → E)
    (limitingObservable : ι → E)
    (denominatorMajorant numeratorMajorant : ι → ℝ)
    (hdenominatorMajorant : Summable denominatorMajorant)
    (hnumeratorMajorant : Summable numeratorMajorant)
    (hcontribution : ∀ i, Tendsto (fun a => contribution a i) l
      (𝓝 (if data.codimension i = data.minimumCodimension then
        data.coefficient i else 0)))
    (hobservable : ∀ i, Tendsto (fun a => observable a i) l
      (𝓝 (limitingObservable i)))
    (hdenominatorDom : ∀ᶠ a in l, ∀ i,
      ‖contribution a i‖ ≤ denominatorMajorant i)
    (hnumeratorDom : ∀ᶠ a in l, ∀ i,
      ‖contribution a i • observable a i‖ ≤ numeratorMajorant i) :
    Tendsto (posteriorBarycenter contribution observable) l
      (𝓝 (selectedBarycenter data limitingObservable)) := by
  have hdenominator :
      Tendsto (fun a => ∑' i, contribution a i) l
        (𝓝 (leadingCoefficient data)) := by
    simpa [leadingCoefficient] using
      tendsto_tsum_of_dominated_convergence hdenominatorMajorant
        hcontribution hdenominatorDom
  have hweightedBranch : ∀ i,
      Tendsto (fun a => contribution a i • observable a i) l
        (𝓝 ((if data.codimension i = data.minimumCodimension then
          data.coefficient i else 0) • limitingObservable i)) := by
    intro i
    exact (hcontribution i).smul (hobservable i)
  have hnumerator :
      Tendsto (fun a => ∑' i, contribution a i • observable a i) l
        (𝓝 (∑' i, (if data.codimension i = data.minimumCodimension then
          data.coefficient i else 0) • limitingObservable i)) :=
    tendsto_tsum_of_dominated_convergence hnumeratorMajorant
      hweightedBranch hnumeratorDom
  unfold posteriorBarycenter selectedBarycenter
  exact (hdenominator.inv₀ (ne_of_gt (leadingCoefficient_pos data))).smul hnumerator

/-! ## Circle-versus-point velocity specialization -/

/-- The countable interface induced by the existing finite circle/point data:
the circle has normal codimension one and the isolated regular point has
normal codimension two. -/
def circlePointCountableData
    (circleCoefficient pointCoefficient : ℝ)
    (hcircle : 0 < circleCoefficient) (hpoint : 0 < pointCoefficient) :
    CountableStratifiedData Bool :=
  ofFiniteStratifiedData
    (VPSP.FiniteStratifiedGaussianPosteriorSelection.circlePointData
      circleCoefficient pointCoefficient hcircle hpoint)

def circlePointObservable {E : Type*}
    (circleObservable pointObservable : E) : Bool → E
  | false => circleObservable
  | true => pointObservable

/-- Exact Gaussian-power circle-versus-point interface.  For any Banach-valued
velocity observable, the codimension-one circle velocity survives and the
codimension-two point velocity disappears.  The positive coefficients and
velocities are abstract local-asymptotic outputs, not geometric assertions. -/
theorem circlePointPosteriorBarycenter_tendsto_circleVelocity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {circleCoefficient pointCoefficient : ℝ}
    (hcircle : 0 < circleCoefficient) (hpoint : 0 < pointCoefficient)
    (circleVelocity pointVelocity : E) :
    Tendsto
      (posteriorBarycenter
        (relativeContribution
          (circlePointCountableData circleCoefficient pointCoefficient
            hcircle hpoint))
        (fun _ε => circlePointObservable circleVelocity pointVelocity))
      (𝓝[>] (0 : ℝ)) (𝓝 circleVelocity) := by
  let data := circlePointCountableData circleCoefficient pointCoefficient
    hcircle hpoint
  let velocity := circlePointObservable circleVelocity pointVelocity
  let numeratorMajorant : Bool → ℝ := fun i =>
    data.coefficient i * ‖velocity i‖
  have hcoefficient : Summable data.coefficient := by
    classical
    exact summable_of_hasFiniteSupport (Set.toFinite _)
  have hnumSummable : Summable numeratorMajorant := by
    classical
    exact summable_of_hasFiniteSupport (Set.toFinite _)
  have hnumDom : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
      ‖relativeContribution data ε i • velocity i‖ ≤ numeratorMajorant i := by
    filter_upwards [eventually_relativeContribution_norm_le_coefficient data]
      with ε hε
    intro i
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hε i) (norm_nonneg _)
  have hlimit := posteriorBarycenter_tendsto_selectedBarycenter_of_tannery
    data (relativeContribution data) (fun _ε => velocity) velocity
    data.coefficient numeratorMajorant hcoefficient hnumSummable
    (relativeContribution_tendsto data)
    (fun i => tendsto_const_nhds)
    (eventually_relativeContribution_norm_le_coefficient data) hnumDom
  have hselected : selectedBarycenter data velocity = circleVelocity := by
    simp [selectedBarycenter, leadingCoefficient, data, velocity,
      circlePointCountableData, ofFiniteStratifiedData,
      circlePointObservable,
      VPSP.FiniteStratifiedGaussianPosteriorSelection.circlePointData,
      hcircle.ne']
  simpa [data, velocity, hselected] using hlimit

/-! ## Compatibility with the countable regular-branch gate -/

/-- Equal-codimension regular branches form a stratified family whose leading
coefficients are exactly the Jacobian-weighted Gaussian branch weights. -/
def ofCountableRegularBranches
    {ι : Type*} [Countable ι] [Nonempty ι] {κ t : ℝ} {z : ℝ × ℝ}
    (branches : CountableRegularPreimageEnumeration ι κ t z)
    (hweight : Summable (countableRegularBranchWeight branches)) :
    CountableStratifiedData ι where
  minimumCodimension := 2
  codimension := fun _ => 2
  coefficient := countableRegularBranchWeight branches
  minimum_le := fun _ => le_rfl
  minimum_attained := ⟨Classical.choice inferInstance, rfl⟩
  coefficient_pos := countableRegularBranchWeight_pos branches
  leading_summable := by simpa using hweight

/-- The scalar part of the actual regular-branch Tannery gate is precisely the
equal-codimension specialization of countable stratified selection.  All
geometric enumeration and branch asymptotics remain explicit hypotheses. -/
theorem countableRegularBranchPosteriorWeight_tendsto
    {ι A : Type*} [Countable ι] [Nonempty ι] {l : Filter A}
    {κ t : ℝ} {z : ℝ × ℝ}
    (branches : CountableRegularPreimageEnumeration ι κ t z)
    (branchDenominator : A → ι → ℝ) (bound : ι → ℝ)
    (hweight : Summable (countableRegularBranchWeight branches))
    (hbound : Summable bound)
    (hbranch : ∀ i, Tendsto (fun a => branchDenominator a i) l
      (𝓝 (countableRegularBranchWeight branches i)))
    (hdom : ∀ᶠ a in l, ∀ i, ‖branchDenominator a i‖ ≤ bound i)
    (i : ι) :
    Tendsto (fun a => posteriorWeight branchDenominator a i) l
      (𝓝 (countableRegularBranchWeight branches i /
        totalCountableRegularBranchWeight branches)) := by
  have hselect := posteriorWeight_tendsto_selectedWeight_of_tannery
    (ofCountableRegularBranches branches hweight)
    branchDenominator bound hbound (by simpa [ofCountableRegularBranches] using hbranch)
    hdom i
  simpa [selectedWeight, ofCountableRegularBranches, leadingCoefficient,
    totalCountableRegularBranchWeight] using hselect

/-! ## Tightness is indispensable -/

/-- The existing escaping unit spike gives the sharp obstruction: pointwise
branch convergence, summability at every prelimit scale, and summability of
the limiting family do not imply convergence of total mass.  Thus the uniform
summable majorant above cannot be deleted. -/
theorem no_countable_selection_without_uniform_tightness :
    (∀ n : ℕ, Tendsto
      (fun k : ℕ =>
        VPSP.RadialTwistMidpointRegularLocalFamily.tannerySpike k n)
      atTop (𝓝 (0 : ℝ))) ∧
    (∀ k : ℕ, Summable
      (VPSP.RadialTwistMidpointRegularLocalFamily.tannerySpike k)) ∧
    Summable (fun _n : ℕ => (0 : ℝ)) ∧
    ¬ Tendsto
      (fun k : ℕ => ∑' n : ℕ,
        VPSP.RadialTwistMidpointRegularLocalFamily.tannerySpike k n)
      atTop (𝓝 (0 : ℝ)) :=
  VPSP.RadialTwistMidpointRegularLocalFamily.pointwise_and_summable_limits_do_not_imply_tsum_limit

end

end VPSP.CountableStratifiedGaussianPosteriorSelection

#print axioms VPSP.CountableStratifiedGaussianPosteriorSelection.leadingCoefficient_pos
#print axioms VPSP.CountableStratifiedGaussianPosteriorSelection.tsum_selectedWeight
#print axioms VPSP.CountableStratifiedGaussianPosteriorSelection.exactPosteriorWeight_tendsto_selectedWeight
#print axioms VPSP.CountableStratifiedGaussianPosteriorSelection.minimumLayerPosteriorMass_tendsto_one_of_tannery
#print axioms VPSP.CountableStratifiedGaussianPosteriorSelection.higherLayerPosteriorMass_tendsto_zero_of_tannery
#print axioms VPSP.CountableStratifiedGaussianPosteriorSelection.posteriorWeight_tendsto_selectedWeight_of_controlled_remainder
#print axioms VPSP.CountableStratifiedGaussianPosteriorSelection.posteriorBarycenter_tendsto_selectedBarycenter_of_tannery
#print axioms VPSP.CountableStratifiedGaussianPosteriorSelection.circlePointPosteriorBarycenter_tendsto_circleVelocity
#print axioms VPSP.CountableStratifiedGaussianPosteriorSelection.countableRegularBranchPosteriorWeight_tendsto
#print axioms VPSP.CountableStratifiedGaussianPosteriorSelection.no_countable_selection_without_uniform_tightness
