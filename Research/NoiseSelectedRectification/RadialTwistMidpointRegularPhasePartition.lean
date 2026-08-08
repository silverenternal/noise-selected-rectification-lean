import Research.NoiseSelectedRectification.RadialTwistMidpointRegularLocalFamily
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Explicit remote phase partition for regular midpoint branches

The pointwise inverse-function charts used by the local Laplace theorem are
not a legitimate infinite partition: their proof-selected radii need not be
uniform, and different charts have not been proved disjoint.  This module
replaces that bookkeeping layer by literal radial half-period cells.  The
cells are measurable and pairwise disjoint, and the actual scalar and vector
source integrals over their union are exactly their infinite sums.

The last section gives the precise remaining analytic contract.  A single
eventual quantifier, outside the branch quantifier, is sufficient for Tannery.
The existing pointwise local Laplace theorems put those quantifiers in the
opposite order.  A diagonal spike proves that this swap cannot be inferred.
-/

namespace VPSP.RadialTwistMidpointRegularPhasePartition

open Filter Set Topology MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistMidpointInfiniteRadialFibers
open VPSP.RadialTwistMidpointRegularLocalFamily

noncomputable section

/-! ## A literal half-period partition -/

/-- Encode descending/rising branch `i` by its consecutive radial
half-period.  Even ordinals are descending and odd ordinals are rising. -/
def midpointRemotePhaseOrdinal (i : ℕ × Bool) : ℕ :=
  2 * i.1 + if i.2 then 1 else 0

theorem midpointRemotePhaseOrdinal_injective :
    Function.Injective midpointRemotePhaseOrdinal := by
  rintro ⟨n, b⟩ ⟨m, d⟩ h
  cases b <;> cases d <;>
    simp [midpointRemotePhaseOrdinal] at h ⊢ <;> omega

theorem midpointRemotePhaseOrdinal_surjective :
    Function.Surjective midpointRemotePhaseOrdinal := by
  intro k
  rcases Nat.even_or_odd' k with ⟨n, h | h⟩
  · exact ⟨(n, false), by simp [midpointRemotePhaseOrdinal, h]⟩
  · exact ⟨(n, true), by simp [midpointRemotePhaseOrdinal, h]⟩

/-- The source cell with squared radius in one half-open remote phase band.
The half-open convention removes the shared boundary exactly, rather than
silently appealing to an almost-everywhere identification. -/
def midpointRemotePhaseCell (i : ℕ × Bool) : Set (ℝ × ℝ) :=
  {z | radiusSquared z ∈
    Ico (4 + (midpointRemotePhaseOrdinal i : ℝ))
      (5 + (midpointRemotePhaseOrdinal i : ℝ))}

theorem measurableSet_midpointRemotePhaseCell (i : ℕ × Bool) :
    MeasurableSet (midpointRemotePhaseCell i) := by
  have hradius : Continuous radiusSquared := by
    unfold radiusSquared
    fun_prop
  exact measurableSet_Ico.preimage hradius.measurable

theorem disjoint_midpointRemotePhaseCell {i j : ℕ × Bool} (hij : i ≠ j) :
    Disjoint (midpointRemotePhaseCell i) (midpointRemotePhaseCell j) := by
  rw [Set.disjoint_left]
  intro z hzi hzj
  change radiusSquared z ∈
    Ico (4 + (midpointRemotePhaseOrdinal i : ℝ))
      (5 + (midpointRemotePhaseOrdinal i : ℝ)) at hzi
  change radiusSquared z ∈
    Ico (4 + (midpointRemotePhaseOrdinal j : ℝ))
      (5 + (midpointRemotePhaseOrdinal j : ℝ)) at hzj
  rcases hzi with ⟨hziLower, hziUpper⟩
  rcases hzj with ⟨hzjLower, hzjUpper⟩
  have hord : midpointRemotePhaseOrdinal i ≠ midpointRemotePhaseOrdinal j :=
    fun h => hij (midpointRemotePhaseOrdinal_injective h)
  rcases lt_or_gt_of_ne hord with hlt | hgt
  · have hstepNat : midpointRemotePhaseOrdinal i + 1 ≤
        midpointRemotePhaseOrdinal j := Nat.succ_le_iff.mpr hlt
    have hstep : (midpointRemotePhaseOrdinal i : ℝ) + 1 ≤
        (midpointRemotePhaseOrdinal j : ℝ) := by
      exact_mod_cast hstepNat
    linarith
  · have hstepNat : midpointRemotePhaseOrdinal j + 1 ≤
        midpointRemotePhaseOrdinal i := Nat.succ_le_iff.mpr hgt
    have hstep : (midpointRemotePhaseOrdinal j : ℝ) + 1 ≤
        (midpointRemotePhaseOrdinal i : ℝ) := by
      exact_mod_cast hstepNat
    linarith

theorem pairwise_disjoint_midpointRemotePhaseCell :
    Pairwise fun i j : ℕ × Bool =>
      Disjoint (midpointRemotePhaseCell i) (midpointRemotePhaseCell j) := by
  intro i j hij
  exact disjoint_midpointRemotePhaseCell hij

/-- The explicit half-period cells cover exactly the remote radial source
region.  This removes the final bookkeeping ambiguity between an abstract
cell union and the physical `radiusSquared ≥ 4` tail. -/
theorem iUnion_midpointRemotePhaseCell :
    (⋃ i : ℕ × Bool, midpointRemotePhaseCell i) =
      {z : ℝ × ℝ | 4 ≤ radiusSquared z} := by
  ext z
  constructor
  · intro hz
    rcases Set.mem_iUnion.1 hz with ⟨i, hi⟩
    change radiusSquared z ∈
      Ico (4 + (midpointRemotePhaseOrdinal i : ℝ))
        (5 + (midpointRemotePhaseOrdinal i : ℝ)) at hi
    have hord : (0 : ℝ) ≤ midpointRemotePhaseOrdinal i := by positivity
    exact hi.1.trans' (by linarith)
  · intro hz
    change 4 ≤ radiusSquared z at hz
    let k : ℕ := ⌊radiusSquared z - 4⌋₊
    have hnonneg : 0 ≤ radiusSquared z - 4 := sub_nonneg.mpr hz
    have hkLower : (k : ℝ) ≤ radiusSquared z - 4 := by
      exact Nat.floor_le hnonneg
    have hkUpper : radiusSquared z - 4 < (k : ℝ) + 1 := by
      exact Nat.lt_floor_add_one _
    rcases midpointRemotePhaseOrdinal_surjective k with ⟨i, hi⟩
    refine Set.mem_iUnion.2 ⟨i, ?_⟩
    change radiusSquared z ∈
      Ico (4 + (midpointRemotePhaseOrdinal i : ℝ))
        (5 + (midpointRemotePhaseOrdinal i : ℝ))
    rw [hi]
    constructor <;> linarith

private theorem midpointRadialEnergy_odd_endpoint (n : ℕ) :
    midpointRadialEnergy (5 + 2 * n) = 0 := by
  have hnonneg : (0 : ℝ) ≤ 5 + 2 * (n : ℝ) := by positivity
  have hsq := midpointRadialAmplitudeSq_sq_eq_energy hnonneg
  rw [midpointRadialAmplitudeSq_odd_endpoint n] at hsq
  norm_num at hsq ⊢
  exact hsq.symm

theorem midpointDescendingRegularPreimage_mem_phaseCell (n : ℕ) :
    midpointDescendingRegularPreimage n ∈
      midpointRemotePhaseCell (n, false) := by
  change radiusSquared (midpointDescendingRegularPreimage n) ∈
    Ico (4 + (midpointRemotePhaseOrdinal (n, false) : ℝ))
      (5 + (midpointRemotePhaseOrdinal (n, false) : ℝ))
  rw [(midpointDescendingRegularPreimage_spec n).2]
  simp only [midpointRemotePhaseOrdinal, Bool.false_eq_true, if_false]
  norm_num [Nat.cast_add, Nat.cast_mul]
  constructor
  · exact (midpointDescendingRadialRoot_spec n).1.1
  · have hle := (midpointDescendingRadialRoot_spec n).1.2
    have hne : midpointDescendingRadialRoot n ≠ 5 + 2 * (n : ℝ) := by
      intro heq
      have hroot := (midpointDescendingRadialRoot_spec n).2
      rw [heq, midpointRadialEnergy_odd_endpoint n] at hroot
      norm_num at hroot
    exact lt_of_le_of_ne hle hne

theorem midpointRisingRemoteRegularPreimage_mem_phaseCell (n : ℕ) :
    midpointRisingRegularPreimage (n + 1) ∈
      midpointRemotePhaseCell (n, true) := by
  change radiusSquared (midpointRisingRegularPreimage (n + 1)) ∈
    Ico (4 + (midpointRemotePhaseOrdinal (n, true) : ℝ))
      (5 + (midpointRemotePhaseOrdinal (n, true) : ℝ))
  rw [(midpointRisingRegularPreimage_spec (n + 1)).2]
  simp only [midpointRemotePhaseOrdinal, if_true]
  norm_num [Nat.cast_add, Nat.cast_mul]
  rcases (midpointRisingRadialRoot_spec (n + 1)).1 with
    ⟨hbandLower, hbandUpper⟩
  have hroot := (midpointRisingRadialRoot_spec (n + 1)).2
  have hend := midpointRadialEnergy_rising_right_endpoint (n + 1)
  have hend' : midpointRadialEnergy (6 + 2 * (n : ℝ)) =
      6 + 2 * (n : ℝ) := by
    have heq : (4 : ℝ) + 2 * ((n + 1 : ℕ) : ℝ) =
        6 + 2 * (n : ℝ) := by
      push_cast
      ring
    simpa only [heq] using hend
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hlower : 5 + 2 * (n : ℝ) ≤
      midpointRisingRadialRoot (n + 1) := by
    push_cast at hbandLower
    linarith
  have hle : midpointRisingRadialRoot (n + 1) ≤ 6 + 2 * (n : ℝ) := by
    push_cast at hbandUpper
    linarith
  have hlt : midpointRisingRadialRoot (n + 1) < 6 + 2 * (n : ℝ) := by
    have hne : midpointRisingRadialRoot (n + 1) ≠ 6 + 2 * (n : ℝ) := by
      intro heq
      rw [heq] at hroot
      nlinarith [hend']
    exact lt_of_le_of_ne hle hne
  constructor
  · linarith [hlower]
  · linarith [hlt]

/-- The complete remote enumeration is aligned with the explicit phase
partition, rather than merely sharing its asymptotic radial scale. -/
theorem midpointRemoteRegularPreimage_mem_phaseCell (i : ℕ × Bool) :
    midpointRemoteRegularPreimage i ∈ midpointRemotePhaseCell i := by
  rcases i with ⟨n, b⟩
  cases b
  · simpa [midpointRemoteRegularPreimage] using
      midpointDescendingRegularPreimage_mem_phaseCell n
  · simpa [midpointRemoteRegularPreimage] using
      midpointRisingRemoteRegularPreimage_mem_phaseCell n

/-! ## Actual scalar/vector phase-cell integrals -/

def midpointRemotePhaseCellSourceIntegral
    (c : ℝ) (i : ℕ × Bool) : ℝ :=
  ∫ z in midpointRemotePhaseCell i,
    midpointActualSourceKernel c z ∂standardGaussianMeasure

def midpointRemotePhaseCellSourceNumerator
    (c : ℝ) (i : ℕ × Bool) : ℝ × ℝ :=
  ∫ z in midpointRemotePhaseCell i,
    midpointActualSourceNumeratorIntegrand c z ∂standardGaussianMeasure

/-- The portion of a phase cell not accounted for by the point-selected IFT
chart.  No set-containment assertion is hidden in this definition: it is the
exact algebraic remainder needed to pass from the local chart atom to the
literal disjoint phase cell. -/
def midpointRemotePhaseCellScalarRemainder
    (c : ℝ) (i : ℕ × Bool) : ℝ :=
  midpointRemotePhaseCellSourceIntegral c i -
    midpointRemoteLocalSourceIntegral c i

def midpointRemotePhaseCellVectorRemainder
    (c : ℝ) (i : ℕ × Bool) : ℝ × ℝ :=
  midpointRemotePhaseCellSourceNumerator c i -
    midpointRemoteLocalSourceNumerator c i

/-- A vanishing off-chart remainder upgrades the already-proved local
Laplace atom to the corresponding literal phase-cell limit. -/
theorem midpointRemotePhaseCellSourceIntegral_tendsto_of_remainder
    (i : ℕ × Bool)
    (hremainder : Tendsto
      (fun c : ℝ => midpointRemotePhaseCellScalarRemainder c i)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun c : ℝ => midpointRemotePhaseCellSourceIntegral c i)
      (𝓝[>] (0 : ℝ)) (𝓝 (midpointRemoteBranchWeight i)) := by
  have hsum := hremainder.add (midpointRemoteLocalSourceIntegral_tendsto i)
  simpa only [midpointRemotePhaseCellScalarRemainder, sub_add_cancel, zero_add]
    using hsum

theorem midpointRemotePhaseCellSourceNumerator_tendsto_of_remainder
    (i : ℕ × Bool)
    (hremainder : Tendsto
      (fun c : ℝ => midpointRemotePhaseCellVectorRemainder c i)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun c : ℝ => midpointRemotePhaseCellSourceNumerator c i)
      (𝓝[>] (0 : ℝ)) (𝓝 (midpointRemoteBranchNumerator i)) := by
  have hsum := hremainder.add (midpointRemoteLocalSourceNumerator_tendsto i)
  simpa only [midpointRemotePhaseCellVectorRemainder, sub_add_cancel, zero_add]
    using hsum

/-- Unlike a sum of arbitrary IFT-chart atoms, this series is exactly the
genuine scalar source integral on the explicit remote phase union. -/
theorem integral_iUnion_midpointRemotePhaseCell_eq_tsum
    {c : ℝ} (hc : 0 < c) :
    (∫ z in ⋃ i : ℕ × Bool, midpointRemotePhaseCell i,
        midpointActualSourceKernel c z ∂standardGaussianMeasure) =
      ∑' i : ℕ × Bool, midpointRemotePhaseCellSourceIntegral c i := by
  unfold midpointRemotePhaseCellSourceIntegral
  apply MeasureTheory.integral_iUnion
  · exact measurableSet_midpointRemotePhaseCell
  · exact pairwise_disjoint_midpointRemotePhaseCell
  · exact (integrable_midpointActualSourceKernel hc).integrableOn

/-- The same exact phase decomposition for the true vector numerator. -/
theorem integral_iUnion_midpointRemotePhaseCellNumerator_eq_tsum
    {c : ℝ} (hc : 0 < c) :
    (∫ z in ⋃ i : ℕ × Bool, midpointRemotePhaseCell i,
        midpointActualSourceNumeratorIntegrand c z
          ∂standardGaussianMeasure) =
      ∑' i : ℕ × Bool, midpointRemotePhaseCellSourceNumerator c i := by
  unfold midpointRemotePhaseCellSourceNumerator
  apply MeasureTheory.integral_iUnion
  · exact measurableSet_midpointRemotePhaseCell
  · exact pairwise_disjoint_midpointRemotePhaseCell
  · exact (integrable_midpointActualSourceNumeratorIntegrand hc).integrableOn

/-- Exact scalar decomposition of the physical remote source region. -/
theorem integral_remoteRadialSource_eq_phaseCell_tsum
    {c : ℝ} (hc : 0 < c) :
    (∫ z in {z : ℝ × ℝ | 4 ≤ radiusSquared z},
        midpointActualSourceKernel c z ∂standardGaussianMeasure) =
      ∑' i : ℕ × Bool, midpointRemotePhaseCellSourceIntegral c i := by
  rw [← iUnion_midpointRemotePhaseCell]
  exact integral_iUnion_midpointRemotePhaseCell_eq_tsum hc

/-- Exact vector decomposition of the physical remote source region. -/
theorem integral_remoteRadialSourceNumerator_eq_phaseCell_tsum
    {c : ℝ} (hc : 0 < c) :
    (∫ z in {z : ℝ × ℝ | 4 ≤ radiusSquared z},
        midpointActualSourceNumeratorIntegrand c z
          ∂standardGaussianMeasure) =
      ∑' i : ℕ × Bool, midpointRemotePhaseCellSourceNumerator c i := by
  rw [← iUnion_midpointRemotePhaseCell]
  exact integral_iUnion_midpointRemotePhaseCellNumerator_eq_tsum hc

/-! ## The exact phase-uniform Tannery interface -/

/-- A genuine phase-uniform scalar estimate closes the infinite exchange on
the actual disjoint cells.  Notice that the eventual quantifier precedes the
branch quantifier. -/
theorem midpointRemotePhaseCellSourceIntegral_tsum_tendsto
    (bound : ℕ × Bool → ℝ)
    (hbound : Summable bound)
    (hbranch : ∀ i : ℕ × Bool,
      Tendsto (fun c : ℝ => midpointRemotePhaseCellSourceIntegral c i)
        (𝓝[>] (0 : ℝ)) (𝓝 (midpointRemoteBranchWeight i)))
    (huniform : ∀ᶠ c : ℝ in 𝓝[>] (0 : ℝ), ∀ i : ℕ × Bool,
      ‖midpointRemotePhaseCellSourceIntegral c i‖ ≤ bound i) :
    Tendsto
      (fun c : ℝ =>
        ∑' i : ℕ × Bool, midpointRemotePhaseCellSourceIntegral c i)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑' i : ℕ × Bool, midpointRemoteBranchWeight i)) := by
  exact tendsto_tsum_of_dominated_convergence hbound hbranch huniform

/-- Shared scalar/vector domination is enough to close both series. -/
theorem midpointRemotePhaseCellScalarVector_tsum_tendsto
    (bound : ℕ × Bool → ℝ)
    (hbound : Summable bound)
    (hscalar : ∀ i : ℕ × Bool,
      Tendsto (fun c : ℝ => midpointRemotePhaseCellSourceIntegral c i)
        (𝓝[>] (0 : ℝ)) (𝓝 (midpointRemoteBranchWeight i)))
    (hvector : ∀ i : ℕ × Bool,
      Tendsto (fun c : ℝ => midpointRemotePhaseCellSourceNumerator c i)
        (𝓝[>] (0 : ℝ)) (𝓝 (midpointRemoteBranchNumerator i)))
    (huniform : ∀ᶠ c : ℝ in 𝓝[>] (0 : ℝ), ∀ i : ℕ × Bool,
      ‖midpointRemotePhaseCellSourceIntegral c i‖ ≤ bound i ∧
      ‖midpointRemotePhaseCellSourceNumerator c i‖ ≤ bound i) :
    Tendsto
        (fun c : ℝ =>
          ∑' i : ℕ × Bool, midpointRemotePhaseCellSourceIntegral c i)
        (𝓝[>] (0 : ℝ))
        (𝓝 (∑' i : ℕ × Bool, midpointRemoteBranchWeight i)) ∧
      Tendsto
        (fun c : ℝ =>
          ∑' i : ℕ × Bool, midpointRemotePhaseCellSourceNumerator c i)
        (𝓝[>] (0 : ℝ))
        (𝓝 (∑' i : ℕ × Bool, midpointRemoteBranchNumerator i)) := by
  constructor
  · exact tendsto_tsum_of_dominated_convergence hbound hscalar
      (huniform.mono fun _ h i => (h i).1)
  · exact tendsto_tsum_of_dominated_convergence hbound hvector
      (huniform.mono fun _ h i => (h i).2)

/-- Fully explicit specialization of the remaining analytic target.  The
shared bound is the already-proved polynomial-geometric branch majorant; the
only inputs left are off-chart decay and one phase-uniform prelimit estimate.
This statement prevents later work from weakening the target to a merely
pointwise or non-summable bound. -/
theorem midpointRemotePhaseCellScalarVector_tsum_tendsto_of_explicit_majorant
    (hscalarRemainder : ∀ i : ℕ × Bool,
      Tendsto (fun c : ℝ => midpointRemotePhaseCellScalarRemainder c i)
        (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hvectorRemainder : ∀ i : ℕ × Bool,
      Tendsto (fun c : ℝ => midpointRemotePhaseCellVectorRemainder c i)
        (𝓝[>] (0 : ℝ)) (𝓝 0))
    (huniform : ∀ᶠ c : ℝ in 𝓝[>] (0 : ℝ), ∀ i : ℕ × Bool,
      ‖midpointRemotePhaseCellSourceIntegral c i‖ ≤
          2 * midpointRemoteBranchNumeratorMajorant i ∧
        ‖midpointRemotePhaseCellSourceNumerator c i‖ ≤
          2 * midpointRemoteBranchNumeratorMajorant i) :
    Tendsto
        (fun c : ℝ =>
          ∑' i : ℕ × Bool, midpointRemotePhaseCellSourceIntegral c i)
        (𝓝[>] (0 : ℝ))
        (𝓝 (∑' i : ℕ × Bool, midpointRemoteBranchWeight i)) ∧
      Tendsto
        (fun c : ℝ =>
          ∑' i : ℕ × Bool, midpointRemotePhaseCellSourceNumerator c i)
        (𝓝[>] (0 : ℝ))
        (𝓝 (∑' i : ℕ × Bool, midpointRemoteBranchNumerator i)) := by
  exact midpointRemotePhaseCellScalarVector_tsum_tendsto
    (fun i => 2 * midpointRemoteBranchNumeratorMajorant i)
    (summable_midpointRemoteBranchNumeratorMajorant.mul_left 2)
    (fun i => midpointRemotePhaseCellSourceIntegral_tendsto_of_remainder i
      (hscalarRemainder i))
    (fun i => midpointRemotePhaseCellSourceNumerator_tendsto_of_remainder i
      (hvectorRemainder i))
    huniform

/-! ## Formal quantifier obstruction -/

/-- Every fixed branch of the diagonal spike is eventually zero. -/
theorem eventually_tannerySpike_eq_zero_pointwise (n : ℕ) :
    ∀ᶠ k : ℕ in atTop, tannerySpike k n = 0 := by
  filter_upwards [eventually_atTop.2
    ⟨n + 1, fun k hk => hk⟩] with k hk
  have hne : k ≠ n := by omega
  simp [tannerySpike, hne]

/-- Pointwise eventual control does not uniformize over infinitely many
branches.  This is exactly the invalid quantifier swap that a family of
nonquantitative IFT charts would require. -/
theorem pointwise_eventually_does_not_imply_uniform_eventually :
    (∀ n : ℕ, ∀ᶠ k : ℕ in atTop, tannerySpike k n = 0) ∧
      ¬ (∀ᶠ k : ℕ in atTop, ∀ n : ℕ, tannerySpike k n = 0) := by
  refine ⟨eventually_tannerySpike_eq_zero_pointwise, ?_⟩
  intro huniform
  have hdiagonal : ∀ᶠ k : ℕ in atTop, tannerySpike k k = 1 :=
    Filter.Eventually.of_forall fun k => by simp [tannerySpike]
  rcases (huniform.and hdiagonal).exists with ⟨k, hk0, hk1⟩
  have : (0 : ℝ) = 1 := (hk0 k).symm.trans hk1
  norm_num at this

end

end VPSP.RadialTwistMidpointRegularPhasePartition

#print axioms VPSP.RadialTwistMidpointRegularPhasePartition.midpointRemotePhaseOrdinal_injective
#print axioms VPSP.RadialTwistMidpointRegularPhasePartition.iUnion_midpointRemotePhaseCell
#print axioms VPSP.RadialTwistMidpointRegularPhasePartition.pairwise_disjoint_midpointRemotePhaseCell
#print axioms VPSP.RadialTwistMidpointRegularPhasePartition.midpointRemoteRegularPreimage_mem_phaseCell
#print axioms VPSP.RadialTwistMidpointRegularPhasePartition.integral_iUnion_midpointRemotePhaseCell_eq_tsum
#print axioms VPSP.RadialTwistMidpointRegularPhasePartition.integral_iUnion_midpointRemotePhaseCellNumerator_eq_tsum
#print axioms VPSP.RadialTwistMidpointRegularPhasePartition.integral_remoteRadialSourceNumerator_eq_phaseCell_tsum
#print axioms VPSP.RadialTwistMidpointRegularPhasePartition.midpointRemotePhaseCellScalarVector_tsum_tendsto
#print axioms VPSP.RadialTwistMidpointRegularPhasePartition.midpointRemotePhaseCellScalarVector_tsum_tendsto_of_explicit_majorant
#print axioms VPSP.RadialTwistMidpointRegularPhasePartition.pointwise_eventually_does_not_imply_uniform_eventually
