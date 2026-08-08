import Research.NoiseSelectedRectification.RadialTwistMidpointRegularLocalNumerator
import Research.NoiseSelectedRectification.RadialTwistPosteriorDenominatorSpatialModulus

/-!
# Regular local-integral families at the midpoint target

This module instantiates the arbitrary-root local Laplace theorem on the
explicit descending/rising remote fiber enumeration.  It records the
summable majorant for the *limiting* branch weights and proves convergence
of every finite chart prefix.

The inverse-function construction is pointwise: it does not provide a
uniform lower bound on the selected chart widths, nor a summable prelimit
majorant.  The last section therefore keeps the infinite-sum boundary
fail-closed.  It gives an exact finite-chart-union/complement decomposition
of the genuine source integral and a minimal spike counterexample showing
that pointwise convergence plus summability of the limiting family does not
by itself permit a Tannery interchange.
-/

namespace VPSP.RadialTwistMidpointRegularLocalFamily

open Filter Set Topology MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPositiveNoiseNumerator
open VPSP.RadialTwistMidpointInfiniteRadialFibers
open VPSP.RadialTwistMidpointRegularLocalChart
open VPSP.RadialTwistMidpointRegularLocalLaplace
open VPSP.RadialTwistMidpointRegularLocalNumerator
open VPSP.RadialTwistPosteriorDenominatorSpatialModulus

noncomputable section

/-! ## Explicit descending/rising chart atoms -/

/-- The complete-fiber subtype point selected by a remote branch index. -/
def midpointRemoteFiberPoint (i : ℕ × Bool) : midpointPiFiber :=
  ⟨midpointRemoteRegularPreimage i,
    (midpointRemoteRegularPreimage_spec i).1⟩

/-- The genuine source integral over the IFT chart at a remote branch. -/
def midpointRemoteLocalSourceIntegral (c : ℝ) (i : ℕ × Bool) : ℝ :=
  midpointRegularLocalSourceIntegral c (midpointRemoteFiberPoint i)

/-- The genuine vector source numerator over the same remote chart. -/
def midpointRemoteLocalSourceNumerator
    (c : ℝ) (i : ℕ × Bool) : ℝ × ℝ :=
  midpointRegularLocalSourceNumerator c (midpointRemoteFiberPoint i)

/-- Every remote chart atom converges to its actual Jacobian branch weight. -/
theorem midpointRemoteLocalSourceIntegral_tendsto (i : ℕ × Bool) :
    Tendsto (fun c : ℝ => midpointRemoteLocalSourceIntegral c i)
      (𝓝[>] (0 : ℝ)) (𝓝 (midpointRemoteBranchWeight i)) := by
  simpa [midpointRemoteLocalSourceIntegral, midpointRemoteFiberPoint,
    midpointRemoteBranchWeight] using
    midpointRegularLocalSourceIntegral_tendsto (midpointRemoteFiberPoint i)

theorem midpointRemoteLocalSourceNumerator_tendsto (i : ℕ × Bool) :
    Tendsto (fun c : ℝ => midpointRemoteLocalSourceNumerator c i)
      (𝓝[>] (0 : ℝ)) (𝓝 (midpointRemoteBranchNumerator i)) := by
  simpa [midpointRemoteLocalSourceNumerator, midpointRemoteFiberPoint,
    midpointRemoteBranchNumerator] using
    midpointRegularLocalSourceNumerator_tendsto (midpointRemoteFiberPoint i)

/-- Descending phase point in period `n`. -/
def midpointDescendingFiberPoint (n : ℕ) : midpointPiFiber :=
  ⟨midpointDescendingRegularPreimage n,
    (midpointDescendingRegularPreimage_spec n).1⟩

/-- Rising phase point after the low-radius prefix. -/
def midpointRisingRemoteFiberPoint (n : ℕ) : midpointPiFiber :=
  ⟨midpointRisingRegularPreimage (n + 1),
    (midpointRisingRegularPreimage_spec (n + 1)).1⟩

def midpointDescendingLocalSourceIntegral (c : ℝ) (n : ℕ) : ℝ :=
  midpointRegularLocalSourceIntegral c (midpointDescendingFiberPoint n)

def midpointRisingRemoteLocalSourceIntegral (c : ℝ) (n : ℕ) : ℝ :=
  midpointRegularLocalSourceIntegral c (midpointRisingRemoteFiberPoint n)

def midpointDescendingLocalSourceNumerator
    (c : ℝ) (n : ℕ) : ℝ × ℝ :=
  midpointRegularLocalSourceNumerator c (midpointDescendingFiberPoint n)

def midpointRisingRemoteLocalSourceNumerator
    (c : ℝ) (n : ℕ) : ℝ × ℝ :=
  midpointRegularLocalSourceNumerator c (midpointRisingRemoteFiberPoint n)

theorem midpointDescendingLocalSourceIntegral_eq_remote (c : ℝ) (n : ℕ) :
    midpointDescendingLocalSourceIntegral c n =
      midpointRemoteLocalSourceIntegral c (n, false) := by
  rfl

theorem midpointRisingRemoteLocalSourceIntegral_eq_remote (c : ℝ) (n : ℕ) :
    midpointRisingRemoteLocalSourceIntegral c n =
      midpointRemoteLocalSourceIntegral c (n, true) := by
  rfl

theorem midpointDescendingLocalSourceNumerator_eq_remote (c : ℝ) (n : ℕ) :
    midpointDescendingLocalSourceNumerator c n =
      midpointRemoteLocalSourceNumerator c (n, false) := by
  rfl

theorem midpointRisingRemoteLocalSourceNumerator_eq_remote (c : ℝ) (n : ℕ) :
    midpointRisingRemoteLocalSourceNumerator c n =
      midpointRemoteLocalSourceNumerator c (n, true) := by
  rfl

theorem midpointDescendingLocalSourceIntegral_tendsto (n : ℕ) :
    Tendsto (fun c : ℝ => midpointDescendingLocalSourceIntegral c n)
      (𝓝[>] (0 : ℝ))
      (𝓝 (midpointPiFiberBranchWeight
        (midpointDescendingRegularPreimage n))) := by
  change Tendsto
    (fun c : ℝ => midpointRegularLocalSourceIntegral c
      (midpointDescendingFiberPoint n))
    (𝓝[>] (0 : ℝ))
    (𝓝 (midpointPiFiberBranchWeight (midpointDescendingFiberPoint n).1))
  exact midpointRegularLocalSourceIntegral_tendsto (midpointDescendingFiberPoint n)

theorem midpointRisingRemoteLocalSourceIntegral_tendsto (n : ℕ) :
    Tendsto (fun c : ℝ => midpointRisingRemoteLocalSourceIntegral c n)
      (𝓝[>] (0 : ℝ))
      (𝓝 (midpointPiFiberBranchWeight
        (midpointRisingRegularPreimage (n + 1)))) := by
  change Tendsto
    (fun c : ℝ => midpointRegularLocalSourceIntegral c
      (midpointRisingRemoteFiberPoint n))
    (𝓝[>] (0 : ℝ))
    (𝓝 (midpointPiFiberBranchWeight (midpointRisingRemoteFiberPoint n).1))
  exact midpointRegularLocalSourceIntegral_tendsto (midpointRisingRemoteFiberPoint n)

theorem midpointDescendingLocalSourceNumerator_tendsto (n : ℕ) :
    Tendsto (fun c : ℝ => midpointDescendingLocalSourceNumerator c n)
      (𝓝[>] (0 : ℝ))
      (𝓝 (midpointPiFiberBranchNumerator
        (midpointDescendingRegularPreimage n))) := by
  change Tendsto
    (fun c : ℝ => midpointRegularLocalSourceNumerator c
      (midpointDescendingFiberPoint n))
    (𝓝[>] (0 : ℝ))
    (𝓝 (midpointPiFiberBranchNumerator (midpointDescendingFiberPoint n).1))
  exact midpointRegularLocalSourceNumerator_tendsto (midpointDescendingFiberPoint n)

theorem midpointRisingRemoteLocalSourceNumerator_tendsto (n : ℕ) :
    Tendsto (fun c : ℝ => midpointRisingRemoteLocalSourceNumerator c n)
      (𝓝[>] (0 : ℝ))
      (𝓝 (midpointPiFiberBranchNumerator
        (midpointRisingRegularPreimage (n + 1)))) := by
  change Tendsto
    (fun c : ℝ => midpointRegularLocalSourceNumerator c
      (midpointRisingRemoteFiberPoint n))
    (𝓝[>] (0 : ℝ))
    (𝓝 (midpointPiFiberBranchNumerator (midpointRisingRemoteFiberPoint n).1))
  exact midpointRegularLocalSourceNumerator_tendsto (midpointRisingRemoteFiberPoint n)

/-- The pointwise-selected chart half-width of a remote branch. -/
def midpointRemoteTargetRadius (i : ℕ × Bool) : ℝ :=
  midpointRegularTargetRadius (midpointRemoteFiberPoint i)

theorem midpointRemoteTargetRadius_pos (i : ℕ × Bool) :
    0 < midpointRemoteTargetRadius i :=
  midpointRegularTargetRadius_pos (midpointRemoteFiberPoint i)

/-- Countermodel for the invalid inference from pointwise positive chart
widths to one uniform positive width.  It has exactly the positivity shape
provided by the pointwise IFT construction and shrinks along the phase
index. -/
def shrinkingPositiveChartWidth (i : ℕ × Bool) : ℝ :=
  1 / (i.1 + 1 : ℕ)

theorem shrinkingPositiveChartWidth_pos (i : ℕ × Bool) :
    0 < shrinkingPositiveChartWidth i := by
  unfold shrinkingPositiveChartWidth
  positivity

theorem shrinkingPositiveChartWidth_has_no_uniform_lower_bound :
    ¬ ∃ δ : ℝ, 0 < δ ∧
      ∀ i : ℕ × Bool, δ ≤ shrinkingPositiveChartWidth i := by
  rintro ⟨δ, hδ, hbound⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  exact (not_lt_of_ge (hbound (n, false))) (by
    simpa [shrinkingPositiveChartWidth] using hn)

/-! ## Limiting majorant and finite-prefix convergence -/

theorem midpointRemoteLocalLimit_le_majorant (i : ℕ × Bool) :
    midpointRemoteBranchWeight i ≤ midpointRemoteBranchWeightMajorant i :=
  midpointRemoteBranchWeight_le_majorant i

theorem summable_midpointRemoteLocalLimitMajorant :
    Summable midpointRemoteBranchWeightMajorant :=
  summable_midpointRemoteBranchWeightMajorant

theorem midpointRemoteBranchWeightMajorant_le_numeratorMajorant
    (i : ℕ × Bool) :
    midpointRemoteBranchWeightMajorant i ≤
      midpointRemoteBranchNumeratorMajorant i := by
  unfold midpointRemoteBranchWeightMajorant
    midpointRemoteBranchNumeratorMajorant
  have hbase : 0 ≤ Real.exp (-2) * Real.exp (-1) ^ i.1 := by positivity
  have hn : 0 ≤ (i.1 : ℝ) := Nat.cast_nonneg i.1
  have hfactor : 1 ≤ (18 + 6 * (i.1 : ℝ)) := by linarith
  nlinarith

/-- One summable phase majorant controls both scalar and vector limiting
branch atoms. -/
theorem midpointRemoteLocalScalarVectorLimits_le_sharedMajorant
    (i : ℕ × Bool) :
    midpointRemoteBranchWeight i ≤
        midpointRemoteBranchNumeratorMajorant i ∧
      ‖midpointRemoteBranchNumerator i‖ ≤
        midpointRemoteBranchNumeratorMajorant i := by
  exact ⟨(midpointRemoteBranchWeight_le_majorant i).trans
      (midpointRemoteBranchWeightMajorant_le_numeratorMajorant i),
    norm_midpointRemoteBranchNumerator_le_majorant i⟩

theorem summable_midpointRemoteLocalSharedMajorant :
    Summable midpointRemoteBranchNumeratorMajorant :=
  summable_midpointRemoteBranchNumeratorMajorant

private theorem midpointRemoteBranchNumeratorMajorant_pos (i : ℕ × Bool) :
    0 < midpointRemoteBranchNumeratorMajorant i := by
  unfold midpointRemoteBranchNumeratorMajorant
  have hn : 0 ≤ (i.1 : ℝ) := Nat.cast_nonneg i.1
  have hfactor : 0 < (18 + 6 * (i.1 : ℝ)) := by linarith
  positivity

theorem eventually_midpointRemoteLocalSourceIntegral_le_sharedMajorant
    (i : ℕ × Bool) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ),
      ‖midpointRemoteLocalSourceIntegral c i‖ ≤
        2 * midpointRemoteBranchNumeratorMajorant i := by
  have ht := (midpointRemoteLocalSourceIntegral_tendsto i).norm
  have hw0 : 0 ≤ midpointRemoteBranchWeight i := by
    exact midpointPiFiberBranchWeight_nonneg _
  have hlim : ‖midpointRemoteBranchWeight i‖ <
      2 * midpointRemoteBranchNumeratorMajorant i := by
    rw [Real.norm_eq_abs, abs_of_nonneg hw0]
    nlinarith [
      (midpointRemoteLocalScalarVectorLimits_le_sharedMajorant i).1,
      midpointRemoteBranchNumeratorMajorant_pos i]
  exact (ht.eventually_lt_const hlim).mono fun _ h => h.le

theorem eventually_midpointRemoteLocalSourceNumerator_le_sharedMajorant
    (i : ℕ × Bool) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ),
      ‖midpointRemoteLocalSourceNumerator c i‖ ≤
        2 * midpointRemoteBranchNumeratorMajorant i := by
  have ht := (midpointRemoteLocalSourceNumerator_tendsto i).norm
  have hlim : ‖midpointRemoteBranchNumerator i‖ <
      2 * midpointRemoteBranchNumeratorMajorant i := by
    nlinarith [
      (midpointRemoteLocalScalarVectorLimits_le_sharedMajorant i).2,
      midpointRemoteBranchNumeratorMajorant_pos i]
  exact (ht.eventually_lt_const hlim).mono fun _ h => h.le

/-- Finite-prefix scalar/vector family.  Outside the chosen prefix it is
literally zero, so its shared phase majorant is summable. -/
def midpointFiniteRemoteLocalSourceIntegral
    (s : Finset (ℕ × Bool)) (c : ℝ) (i : ℕ × Bool) : ℝ :=
  if i ∈ s then midpointRemoteLocalSourceIntegral c i else 0

def midpointFiniteRemoteLocalSourceNumerator
    (s : Finset (ℕ × Bool)) (c : ℝ) (i : ℕ × Bool) : ℝ × ℝ :=
  if i ∈ s then midpointRemoteLocalSourceNumerator c i else 0

def midpointFiniteRemoteLocalSharedMajorant
    (s : Finset (ℕ × Bool)) (i : ℕ × Bool) : ℝ :=
  if i ∈ s then 2 * midpointRemoteBranchNumeratorMajorant i else 0

theorem summable_midpointFiniteRemoteLocalSharedMajorant
    (s : Finset (ℕ × Bool)) :
    Summable (midpointFiniteRemoteLocalSharedMajorant s) := by
  apply summable_of_hasFiniteSupport
  exact s.finite_toSet.subset (by
    intro i hi
    simp only [Function.mem_support] at hi
    by_contra his
    have his' : i ∉ s := by simpa using his
    exact hi (by simp [midpointFiniteRemoteLocalSharedMajorant, his']))

theorem eventually_midpointFiniteRemoteLocal_scalar_vector_le_sharedMajorant
    (s : Finset (ℕ × Bool)) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ i : ℕ × Bool,
      ‖midpointFiniteRemoteLocalSourceIntegral s c i‖ ≤
          midpointFiniteRemoteLocalSharedMajorant s i ∧
        ‖midpointFiniteRemoteLocalSourceNumerator s c i‖ ≤
          midpointFiniteRemoteLocalSharedMajorant s i := by
  have hfinite : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ i ∈ s,
      ‖midpointRemoteLocalSourceIntegral c i‖ ≤
          2 * midpointRemoteBranchNumeratorMajorant i ∧
        ‖midpointRemoteLocalSourceNumerator c i‖ ≤
          2 * midpointRemoteBranchNumeratorMajorant i := by
    rw [eventually_all_finset]
    intro i _
    exact (eventually_midpointRemoteLocalSourceIntegral_le_sharedMajorant i).and
      (eventually_midpointRemoteLocalSourceNumerator_le_sharedMajorant i)
  filter_upwards [hfinite] with c hc i
  by_cases hi : i ∈ s
  · simpa [midpointFiniteRemoteLocalSourceIntegral,
      midpointFiniteRemoteLocalSourceNumerator,
      midpointFiniteRemoteLocalSharedMajorant, hi] using hc i hi
  · simp [midpointFiniteRemoteLocalSourceIntegral,
      midpointFiniteRemoteLocalSourceNumerator,
      midpointFiniteRemoteLocalSharedMajorant, hi]

/-- Finite chart prefixes commute with the positive-noise limit without any
uniform-width or infinite-sum assumption. -/
theorem midpointFiniteRemoteLocalSourceIntegral_tendsto
    (s : Finset (ℕ × Bool)) :
    Tendsto
      (fun c : ℝ => ∑ i ∈ s, midpointRemoteLocalSourceIntegral c i)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑ i ∈ s, midpointRemoteBranchWeight i)) := by
  exact tendsto_finsetSum s fun i _ => midpointRemoteLocalSourceIntegral_tendsto i

theorem midpointFiniteRemoteLocalSourceNumerator_tendsto
    (s : Finset (ℕ × Bool)) :
    Tendsto
      (fun c : ℝ => ∑ i ∈ s, midpointRemoteLocalSourceNumerator c i)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑ i ∈ s, midpointRemoteBranchNumerator i)) := by
  exact tendsto_finsetSum s fun i _ => midpointRemoteLocalSourceNumerator_tendsto i

/-- Both phase branches in periods strictly below `N`. -/
def midpointRemotePrefixIndices (N : ℕ) : Finset (ℕ × Bool) :=
  (Finset.range N).product Finset.univ

def midpointRemoteLocalPrefixIntegral (c : ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ midpointRemotePrefixIndices N, midpointRemoteLocalSourceIntegral c i

def midpointRemoteLocalPrefixNumerator (c : ℝ) (N : ℕ) : ℝ × ℝ :=
  ∑ i ∈ midpointRemotePrefixIndices N, midpointRemoteLocalSourceNumerator c i

theorem midpointRemoteLocalPrefixIntegral_tendsto (N : ℕ) :
    Tendsto (fun c : ℝ => midpointRemoteLocalPrefixIntegral c N)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑ i ∈ midpointRemotePrefixIndices N,
        midpointRemoteBranchWeight i)) := by
  simpa [midpointRemoteLocalPrefixIntegral] using
    midpointFiniteRemoteLocalSourceIntegral_tendsto
      (midpointRemotePrefixIndices N)

theorem midpointRemoteLocalPrefixNumerator_tendsto (N : ℕ) :
    Tendsto (fun c : ℝ => midpointRemoteLocalPrefixNumerator c N)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑ i ∈ midpointRemotePrefixIndices N,
        midpointRemoteBranchNumerator i)) := by
  simpa [midpointRemoteLocalPrefixNumerator] using
    midpointFiniteRemoteLocalSourceNumerator_tendsto
      (midpointRemotePrefixIndices N)

/-! ## Exact finite-chart complement in the genuine source integral -/

/-- Union of a finite selection of genuine inverse-chart source sets. -/
def midpointFiniteRemoteChartUnion (s : Finset (ℕ × Bool)) : Set (ℝ × ℝ) :=
  ⋃ i ∈ s, midpointRegularChartSource (midpointRemoteFiberPoint i)

theorem isCompact_midpointFiniteRemoteChartUnion (s : Finset (ℕ × Bool)) :
    IsCompact (midpointFiniteRemoteChartUnion s) := by
  unfold midpointFiniteRemoteChartUnion
  exact s.isCompact_biUnion fun i _ =>
    isCompact_midpointRegularChartSource (midpointRemoteFiberPoint i)

/-- The actual positive-noise likelihood as a function of the Gaussian
source point. -/
def midpointActualSourceKernel (c : ℝ) (z : ℝ × ℝ) : ℝ :=
  additiveGaussianKernelReal (ouPosteriorVariance c (1 / 2 : ℝ))
    (ouContractedInterpolation Real.pi c (1 / 2 : ℝ) z) (1, 0)

/-- Actual vector numerator integrand against the Gaussian source law. -/
def midpointActualSourceNumeratorIntegrand
    (c : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  midpointActualSourceKernel c z • midpointConditionalResponse z

/-- Complete genuine source integral at the midpoint target. -/
def midpointCompleteSourceIntegral (c : ℝ) : ℝ :=
  ∫ z, midpointActualSourceKernel c z ∂standardGaussianMeasure

def midpointCompleteSourceNumerator (c : ℝ) : ℝ × ℝ :=
  ∫ z, midpointActualSourceNumeratorIntegrand c z ∂standardGaussianMeasure

/-- Contribution from a finite union of regular source charts. -/
def midpointFiniteRemoteChartUnionIntegral
    (c : ℝ) (s : Finset (ℕ × Bool)) : ℝ :=
  ∫ z in midpointFiniteRemoteChartUnion s,
    midpointActualSourceKernel c z ∂standardGaussianMeasure

def midpointFiniteRemoteChartUnionNumerator
    (c : ℝ) (s : Finset (ℕ × Bool)) : ℝ × ℝ :=
  ∫ z in midpointFiniteRemoteChartUnion s,
    midpointActualSourceNumeratorIntegrand c z ∂standardGaussianMeasure

/-- Explicit correction outside the chosen finite regular-chart prefix. -/
def midpointFiniteRegularComplementIntegral
    (c : ℝ) (s : Finset (ℕ × Bool)) : ℝ :=
  ∫ z in (midpointFiniteRemoteChartUnion s)ᶜ,
    midpointActualSourceKernel c z ∂standardGaussianMeasure

def midpointFiniteRegularComplementNumerator
    (c : ℝ) (s : Finset (ℕ × Bool)) : ℝ × ℝ :=
  ∫ z in (midpointFiniteRemoteChartUnion s)ᶜ,
    midpointActualSourceNumeratorIntegrand c z ∂standardGaussianMeasure

/-- Concrete remote phase prefix and its exact outside correction. -/
def midpointRemoteChartPrefix (N : ℕ) : Set (ℝ × ℝ) :=
  midpointFiniteRemoteChartUnion (midpointRemotePrefixIndices N)

def midpointRemoteChartPrefixIntegral (c : ℝ) (N : ℕ) : ℝ :=
  midpointFiniteRemoteChartUnionIntegral c (midpointRemotePrefixIndices N)

def midpointRemoteChartPrefixNumerator (c : ℝ) (N : ℕ) : ℝ × ℝ :=
  midpointFiniteRemoteChartUnionNumerator c (midpointRemotePrefixIndices N)

def midpointRemoteChartCorrection (c : ℝ) (N : ℕ) : ℝ :=
  midpointFiniteRegularComplementIntegral c (midpointRemotePrefixIndices N)

def midpointRemoteChartNumeratorCorrection (c : ℝ) (N : ℕ) : ℝ × ℝ :=
  midpointFiniteRegularComplementNumerator c (midpointRemotePrefixIndices N)

theorem integrable_midpointActualSourceKernel {c : ℝ} (hc : 0 < c) :
    Integrable (midpointActualSourceKernel c) standardGaussianMeasure := by
  exact additiveGaussianKernelReal_integrable_source
    (ouPosteriorVariance_pos (c := c) (t := (1 / 2 : ℝ)) hc (by norm_num))
    Real.pi c (1 / 2 : ℝ) (1, 0)

theorem integrable_midpointActualSourceNumeratorIntegrand
    {c : ℝ} (hc : 0 < c) :
    Integrable (midpointActualSourceNumeratorIntegrand c)
      standardGaussianMeasure := by
  change Integrable
    (posteriorNumeratorIntegrand Real.pi c (1 / 2 : ℝ) (1, 0))
      standardGaussianMeasure
  exact posteriorNumeratorIntegrand_integrable hc (by norm_num) (1, 0)

/-- A chart atom defined with Gaussian density against volume is exactly the
restriction of the genuine Gaussian source integral. -/
theorem midpointRemoteLocalSourceIntegral_eq_setIntegral
    (c : ℝ) (i : ℕ × Bool) :
    midpointRemoteLocalSourceIntegral c i =
      ∫ z in midpointRegularChartSource (midpointRemoteFiberPoint i),
        midpointActualSourceKernel c z ∂standardGaussianMeasure := by
  rw [show standardGaussianMeasure =
      volume.withDensity standardGaussianDensity by rfl]
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
    standardGaussianDensity_measurable
    (Filter.Eventually.of_forall fun z => by
      unfold standardGaussianDensity
      exact ENNReal.ofReal_lt_top)
    (midpointActualSourceKernel c)
    (isCompact_midpointRegularChartSource
      (midpointRemoteFiberPoint i)).measurableSet]
  unfold midpointRemoteLocalSourceIntegral midpointRegularLocalSourceIntegral
  apply integral_congr_ae
  filter_upwards with z
  simp only [midpointActualSourceKernel, smul_eq_mul]
  ring

theorem midpointRemoteLocalSourceNumerator_eq_setIntegral
    (c : ℝ) (i : ℕ × Bool) :
    midpointRemoteLocalSourceNumerator c i =
      ∫ z in midpointRegularChartSource (midpointRemoteFiberPoint i),
        midpointActualSourceNumeratorIntegrand c z
          ∂standardGaussianMeasure := by
  rw [show standardGaussianMeasure =
      volume.withDensity standardGaussianDensity by rfl]
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
    standardGaussianDensity_measurable
    (Filter.Eventually.of_forall fun z => by
      unfold standardGaussianDensity
      exact ENNReal.ofReal_lt_top)
    (midpointActualSourceNumeratorIntegrand c)
    (isCompact_midpointRegularChartSource
      (midpointRemoteFiberPoint i)).measurableSet]
  unfold midpointRemoteLocalSourceNumerator midpointRegularLocalSourceNumerator
    midpointActualSourceNumeratorIntegrand midpointActualSourceKernel
  apply integral_congr_ae
  filter_upwards with z
  rw [smul_smul]
  congr 1
  ring

/-- Exact regular-prefix plus explicit-complement identity.  No disjointness
of different local charts is claimed or needed. -/
theorem midpointCompleteSourceIntegral_eq_finiteChartUnion_add_complement
    {c : ℝ} (hc : 0 < c) (s : Finset (ℕ × Bool)) :
    midpointCompleteSourceIntegral c =
      midpointFiniteRemoteChartUnionIntegral c s +
        midpointFiniteRegularComplementIntegral c s := by
  unfold midpointCompleteSourceIntegral midpointFiniteRemoteChartUnionIntegral
    midpointFiniteRegularComplementIntegral
  exact (integral_add_compl
    (isCompact_midpointFiniteRemoteChartUnion s).measurableSet
    (integrable_midpointActualSourceKernel hc)).symm

theorem midpointCompleteSourceNumerator_eq_finiteChartUnion_add_complement
    {c : ℝ} (hc : 0 < c) (s : Finset (ℕ × Bool)) :
    midpointCompleteSourceNumerator c =
      midpointFiniteRemoteChartUnionNumerator c s +
        midpointFiniteRegularComplementNumerator c s := by
  unfold midpointCompleteSourceNumerator midpointFiniteRemoteChartUnionNumerator
    midpointFiniteRegularComplementNumerator
  exact (integral_add_compl
    (isCompact_midpointFiniteRemoteChartUnion s).measurableSet
    (integrable_midpointActualSourceNumeratorIntegrand hc)).symm

theorem midpointCompleteSourceIntegral_eq_remotePrefix_add_correction
    {c : ℝ} (hc : 0 < c) (N : ℕ) :
    midpointCompleteSourceIntegral c =
      midpointRemoteChartPrefixIntegral c N +
        midpointRemoteChartCorrection c N := by
  exact midpointCompleteSourceIntegral_eq_finiteChartUnion_add_complement
    hc (midpointRemotePrefixIndices N)

theorem midpointCompleteSourceNumerator_eq_remotePrefix_add_correction
    {c : ℝ} (hc : 0 < c) (N : ℕ) :
    midpointCompleteSourceNumerator c =
      midpointRemoteChartPrefixNumerator c N +
        midpointRemoteChartNumeratorCorrection c N := by
  exact midpointCompleteSourceNumerator_eq_finiteChartUnion_add_complement
    hc (midpointRemotePrefixIndices N)

/-! ## Minimal obstruction to an unjustified infinite Tannery step -/

/-- A unit mass escaping along the branch index. -/
def tannerySpike (k n : ℕ) : ℝ :=
  if k = n then 1 else 0

theorem tannerySpike_pointwise_tendsto_zero (n : ℕ) :
    Tendsto (fun k : ℕ => tannerySpike k n) atTop (𝓝 (0 : ℝ)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_atTop.2 ⟨n + 1, fun k hk => hk⟩] with k hk
  have hne : k ≠ n := by omega
  simp [tannerySpike, hne]

theorem summable_tannerySpike (k : ℕ) :
    Summable (tannerySpike k) := by
  apply summable_of_hasFiniteSupport
  exact (Set.finite_singleton k).subset (by
    intro n hn
    simp only [Set.mem_singleton_iff]
    by_contra hnk
    have hkn : k ≠ n := fun h => hnk h.symm
    simp [Function.mem_support, tannerySpike, hkn] at hn)

theorem tsum_tannerySpike (k : ℕ) :
    ∑' n : ℕ, tannerySpike k n = 1 := by
  unfold tannerySpike
  exact tsum_ite_eq' k (fun _n : ℕ => (1 : ℝ))

theorem tannerySpike_tsum_not_tendsto_zero :
    ¬ Tendsto (fun k : ℕ => ∑' n : ℕ, tannerySpike k n)
      atTop (𝓝 (0 : ℝ)) := by
  intro hzero
  have hone : Tendsto (fun k : ℕ => ∑' n : ℕ, tannerySpike k n)
      atTop (𝓝 (1 : ℝ)) := by
    simpa only [tsum_tannerySpike] using tendsto_const_nhds
  have : (1 : ℝ) = 0 := tendsto_nhds_unique hone hzero
  norm_num at this

/-- Pointwise convergence, summability of every prelimit family, and a
summable majorant for the limiting zero family still do not identify the
limit of the infinite sums.  A genuine uniform prelimit majorant or an
explicit tail estimate is therefore indispensable. -/
theorem pointwise_and_summable_limits_do_not_imply_tsum_limit :
    (∀ n : ℕ, Tendsto (fun k : ℕ => tannerySpike k n)
      atTop (𝓝 (0 : ℝ))) ∧
    (∀ k : ℕ, Summable (tannerySpike k)) ∧
    Summable (fun _n : ℕ => (0 : ℝ)) ∧
    ¬ Tendsto (fun k : ℕ => ∑' n : ℕ, tannerySpike k n)
      atTop (𝓝 (0 : ℝ)) := by
  exact ⟨tannerySpike_pointwise_tendsto_zero, summable_tannerySpike,
    summable_zero, tannerySpike_tsum_not_tendsto_zero⟩

end

end VPSP.RadialTwistMidpointRegularLocalFamily

#print axioms VPSP.RadialTwistMidpointRegularLocalFamily.midpointRemoteLocalSourceIntegral_tendsto
#print axioms VPSP.RadialTwistMidpointRegularLocalFamily.midpointRemoteLocalSourceNumerator_tendsto
#print axioms VPSP.RadialTwistMidpointRegularLocalFamily.midpointFiniteRemoteLocalSourceIntegral_tendsto
#print axioms VPSP.RadialTwistMidpointRegularLocalFamily.eventually_midpointFiniteRemoteLocal_scalar_vector_le_sharedMajorant
#print axioms VPSP.RadialTwistMidpointRegularLocalFamily.midpointCompleteSourceIntegral_eq_finiteChartUnion_add_complement
#print axioms VPSP.RadialTwistMidpointRegularLocalFamily.midpointCompleteSourceNumerator_eq_finiteChartUnion_add_complement
#print axioms VPSP.RadialTwistMidpointRegularLocalFamily.pointwise_and_summable_limits_do_not_imply_tsum_limit
