import Research.NoiseSelectedRectification.RadialTwistMidpointTargetCompactGap
import Research.NoiseSelectedRectification.RadialTwistCausticLaw

/-!
# Phase-safe regular midpoint neighborhoods

The inverse-function theorem supplies a chart at every regular midpoint root,
but its proof-selected radius is not uniform in the remote phase index.  This
file makes no such uniformization.  For each literal half-period cell it
selects a closed metric ball which is simultaneously contained in that cell
and in the already-constructed IFT chart.  The two off-ball pieces embed in
fixed compact sets avoiding the true target fibre, so the target-gap lemma
forces their scalar and vector integrals to vanish.

Consequently the algebraic cell-minus-chart remainders from the explicit
phase partition really converge to zero.  The construction is pointwise in
the phase index; a separate simultaneous estimate is still required before
Tannery may be applied.
-/

namespace VPSP.RadialTwistMidpointRegularPhaseSafeNeighborhood

open Filter Set Topology MeasureTheory Metric
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistDissipation
open VPSP.PlanarEnergyNormBridge
open VPSP.RadialTwistCoreJacobian
open VPSP.RadialTwistCoreOverlap
open VPSP.RadialTwistCausticLaw
open VPSP.RadialTwistOUContractedMap
open VPSP.TranslatedDilatedGaussianMass
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPositiveNoiseNumerator
open VPSP.RadialTwistMidpointInfiniteRadialFibers
open VPSP.RadialTwistMidpointRegularLocalChart
open VPSP.RadialTwistMidpointRegularLocalFamily
open VPSP.RadialTwistMidpointRegularLocalNumerator
open VPSP.RadialTwistMidpointRegularPhasePartition
open VPSP.RadialTwistMidpointTargetCompactGap
open VPSP.RadialTwistPosteriorDenominatorSpatialModulus

noncomputable section

local instance : Measure.IsAddHaarMeasure volume (G := ℝ × ℝ) :=
  Measure.prod.instIsAddHaarMeasure _ _

private def phaseLower (i : ℕ × Bool) : ℝ :=
  4 + midpointRemotePhaseOrdinal i

private def phaseUpper (i : ℕ × Bool) : ℝ :=
  5 + midpointRemotePhaseOrdinal i

/-- The closed radial cell used only as a compact envelope.  The physical
partition remains half-open, so no boundary is counted twice. -/
def midpointRemoteClosedPhaseCell (i : ℕ × Bool) : Set (ℝ × ℝ) :=
  {z | radiusSquared z ∈ Icc (phaseLower i) (phaseUpper i)}

theorem midpointRemotePhaseCell_subset_closed (i : ℕ × Bool) :
    midpointRemotePhaseCell i ⊆ midpointRemoteClosedPhaseCell i := by
  intro z hz
  exact ⟨hz.1, hz.2.le⟩

theorem measurableSet_midpointRemoteClosedPhaseCell (i : ℕ × Bool) :
    MeasurableSet (midpointRemoteClosedPhaseCell i) := by
  have hradius : Continuous radiusSquared := by
    unfold radiusSquared
    fun_prop
  exact measurableSet_Icc.preimage hradius.measurable

theorem isCompact_midpointRemoteClosedPhaseCell (i : ℕ × Bool) :
    IsCompact (midpointRemoteClosedPhaseCell i) := by
  have hradius : Continuous radiusSquared := by
    unfold radiusSquared
    fun_prop
  have hclosed : IsClosed (midpointRemoteClosedPhaseCell i) :=
    isClosed_Icc.preimage hradius
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨hclosed, ?_⟩
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)]
  refine ⟨Real.sqrt (phaseUpper i), ?_⟩
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  have hu0 : 0 ≤ phaseUpper i := by
    unfold phaseUpper midpointRemotePhaseOrdinal
    positivity
  rw [Prod.norm_def, max_le_iff]
  constructor
  · rw [Real.norm_eq_abs, ← (sq_le_sq₀ (abs_nonneg z.1)
      (Real.sqrt_nonneg (phaseUpper i)))]
    rw [sq_abs, Real.sq_sqrt hu0]
    change z.1 ^ 2 + z.2 ^ 2 ∈ Icc (phaseLower i) (phaseUpper i) at hz
    rcases hz with ⟨_, hzupper⟩
    nlinarith [sq_nonneg z.2]
  · rw [Real.norm_eq_abs, ← (sq_le_sq₀ (abs_nonneg z.2)
      (Real.sqrt_nonneg (phaseUpper i)))]
    rw [sq_abs, Real.sq_sqrt hu0]
    change z.1 ^ 2 + z.2 ^ 2 ∈ Icc (phaseLower i) (phaseUpper i) at hz
    rcases hz with ⟨_, hzupper⟩
    nlinarith [sq_nonneg z.1]

private theorem midpointRadialEnergy_four : midpointRadialEnergy 4 = 4 := by
  unfold midpointRadialEnergy
  norm_num

private theorem midpointRadialEnergy_odd_endpoint (n : ℕ) :
    midpointRadialEnergy (5 + 2 * n) = 0 := by
  have hnonneg : (0 : ℝ) ≤ 5 + 2 * (n : ℝ) := by positivity
  have hsq := midpointRadialAmplitudeSq_sq_eq_energy hnonneg
  rw [midpointRadialAmplitudeSq_odd_endpoint n] at hsq
  norm_num at hsq ⊢
  exact hsq.symm

/-- A true target-fibre point in a closed phase cell is its designated root.
The boundary points are excluded by the exact radial-energy values, not by an
almost-everywhere convention. -/
theorem midpointRemoteClosedPhaseCell_fiber_unique
    (i : ℕ × Bool) {z : ℝ × ℝ}
    (hz : z ∈ midpointRemoteClosedPhaseCell i)
    (hfiber : z ∈ midpointPiFiber) :
    z = midpointRemoteRegularPreimage i := by
  have henergy := midpointPiFiber_energy_eq_one hfiber
  rcases i with ⟨n, b⟩
  cases b
  · simp only [midpointRemoteRegularPreimage, Bool.false_eq_true,
      ↓reduceIte]
    have hband : radiusSquared z ∈
        Icc (4 + 2 * (n : ℝ)) (5 + 2 * (n : ℝ)) := by
      simpa [midpointRemoteClosedPhaseCell, phaseLower, phaseUpper,
        midpointRemotePhaseOrdinal, Nat.cast_mul] using hz
    have hroot : radiusSquared z = midpointDescendingRadialRoot n :=
      midpointRadialEnergy_descending_root_unique n hband
        (midpointDescendingRadialRoot_spec n).1 henergy
        (midpointDescendingRadialRoot_spec n).2
    exact midpointPiFiber_eq_of_radiusSquared_eq hfiber
      (midpointDescendingRegularPreimage_spec n).1
      (by rw [(midpointDescendingRegularPreimage_spec n).2, ← hroot])
  · simp only [midpointRemoteRegularPreimage, ↓reduceIte]
    have hz' : radiusSquared z ∈
        Icc (5 + 2 * (n : ℝ)) (6 + 2 * (n : ℝ)) := by
      change radiusSquared z ∈
        Icc (4 + (midpointRemotePhaseOrdinal (n, true) : ℝ))
          (5 + (midpointRemotePhaseOrdinal (n, true) : ℝ)) at hz
      have hord : (midpointRemotePhaseOrdinal (n, true) : ℝ) =
          2 * (n : ℝ) + 1 := by
        simp [midpointRemotePhaseOrdinal]
      rw [hord] at hz
      constructor <;> nlinarith [hz.1, hz.2]
    have hband : radiusSquared z ∈
        Icc (3 + 2 * ((n + 1 : ℕ) : ℝ))
          (4 + 2 * ((n + 1 : ℕ) : ℝ)) := by
      push_cast
      constructor <;> nlinarith [hz'.1, hz'.2]
    have hroot : radiusSquared z = midpointRisingRadialRoot (n + 1) :=
      midpointRadialEnergy_rising_root_unique (n + 1) hband
        (midpointRisingRadialRoot_spec (n + 1)).1 henergy
        (midpointRisingRadialRoot_spec (n + 1)).2
    exact midpointPiFiber_eq_of_radiusSquared_eq hfiber
      (midpointRisingRegularPreimage_spec (n + 1)).1
      (by rw [(midpointRisingRegularPreimage_spec (n + 1)).2, ← hroot])

private theorem midpointRemoteRegularPreimage_strict_phase_bounds
    (i : ℕ × Bool) :
    phaseLower i < radiusSquared (midpointRemoteRegularPreimage i) ∧
      radiusSquared (midpointRemoteRegularPreimage i) < phaseUpper i := by
  rcases i with ⟨n, b⟩
  cases b
  · simp only [midpointRemoteRegularPreimage, Bool.false_eq_true,
      ↓reduceIte, phaseLower, phaseUpper, midpointRemotePhaseOrdinal]
    rw [(midpointDescendingRegularPreimage_spec n).2]
    have hband := (midpointDescendingRadialRoot_spec n).1
    have hl : 4 + 2 * (n : ℝ) < midpointDescendingRadialRoot n := by
      exact lt_of_le_of_ne hband.1 fun heq => by
        have hroot := (midpointDescendingRadialRoot_spec n).2
        have hleft := midpointRadialEnergy_rising_right_endpoint n
        rw [heq, hroot] at hleft
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith [hleft]
    have hu : midpointDescendingRadialRoot n < 5 + 2 * (n : ℝ) := by
      exact lt_of_le_of_ne hband.2 fun heq => by
        have hroot := (midpointDescendingRadialRoot_spec n).2
        rw [heq, midpointRadialEnergy_odd_endpoint n] at hroot
        norm_num at hroot
    constructor
    · have hcast : ((2 * n + 0 : ℕ) : ℝ) = 2 * (n : ℝ) := by
        push_cast
        ring
      rw [hcast]
      linarith [hl]
    · have hcast : ((2 * n + 0 : ℕ) : ℝ) = 2 * (n : ℝ) := by
        push_cast
        ring
      rw [hcast]
      linarith [hu]
  · simp only [midpointRemoteRegularPreimage, ↓reduceIte, phaseLower,
      phaseUpper, midpointRemotePhaseOrdinal]
    rw [(midpointRisingRegularPreimage_spec (n + 1)).2]
    have hband := (midpointRisingRadialRoot_spec (n + 1)).1
    have hroot := (midpointRisingRadialRoot_spec (n + 1)).2
    push_cast at hband
    have hl : 5 + 2 * (n : ℝ) < midpointRisingRadialRoot (n + 1) := by
      apply lt_of_le_of_ne (by nlinarith [hband.1])
      intro heq
      have hleft := midpointRadialEnergy_rising_left_endpoint (n + 1)
      have hendpoint : (3 : ℝ) + 2 * ((n + 1 : ℕ) : ℝ) =
          5 + 2 * (n : ℝ) := by push_cast; ring
      rw [hendpoint, heq, hroot] at hleft
      norm_num at hleft
    have hu : midpointRisingRadialRoot (n + 1) < 6 + 2 * (n : ℝ) := by
      apply lt_of_le_of_ne (by nlinarith [hband.2])
      intro heq
      have hright := midpointRadialEnergy_rising_right_endpoint (n + 1)
      have hendpoint : (4 : ℝ) + 2 * ((n + 1 : ℕ) : ℝ) =
          6 + 2 * (n : ℝ) := by push_cast; ring
      rw [hendpoint, ← heq, hroot] at hright
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    constructor
    · have hcast : ((2 * n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 1 := by
        push_cast
        ring
      rw [hcast]
      linarith [hl]
    · have hcast : ((2 * n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 1 := by
        push_cast
        ring
      rw [hcast]
      linarith [hu]

private theorem midpointRemotePhaseCell_mem_nhds_root (i : ℕ × Bool) :
    midpointRemotePhaseCell i ∈
      𝓝 (midpointRemoteRegularPreimage i) := by
  let U : Set (ℝ × ℝ) :=
    {z | radiusSquared z ∈ Ioo (phaseLower i) (phaseUpper i)}
  have hUopen : IsOpen U := by
    have hradius : Continuous radiusSquared := by
      unfold radiusSquared
      fun_prop
    exact isOpen_Ioo.preimage hradius
  have hrootU : midpointRemoteRegularPreimage i ∈ U :=
    midpointRemoteRegularPreimage_strict_phase_bounds i
  apply mem_of_superset (hUopen.mem_nhds hrootU)
  intro z hz
  exact ⟨hz.1.le, hz.2⟩

private theorem midpointRemoteChartSource_mem_nhds_root (i : ℕ × Bool) :
    midpointRegularChartSource (midpointRemoteFiberPoint i) ∈
      𝓝 (midpointRemoteRegularPreimage i) := by
  let x := midpointRemoteFiberPoint i
  let e := midpointRegularLocalHomeomorph x
  let δ := midpointRegularTargetRadius x
  let targetBall : Set (ℝ × ℝ) := Metric.ball ((1, 0) : ℝ × ℝ) (δ / 2)
  have hδ : 0 < δ := midpointRegularTargetRadius_pos x
  have htargetBall : targetBall ∈ 𝓝 ((1, 0) : ℝ × ℝ) :=
    Metric.ball_mem_nhds _ (half_pos hδ)
  have htargetSubset : targetBall ⊆
      localBox ((1, 0) : ℝ × ℝ) δ 1 := by
    intro y hy
    have hynorm : ‖y - ((1, 0) : ℝ × ℝ)‖ < δ / 2 := by
      simpa [targetBall, dist_eq_norm] using hy
    simp only [Prod.norm_def, Real.norm_eq_abs, max_lt_iff,
      Prod.fst_sub, Prod.snd_sub] at hynorm
    rcases hynorm with ⟨h1, h2⟩
    rw [abs_lt] at h1 h2
    rw [mem_localBox_iff]
    norm_num
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [half_pos hδ]
  have hsource : e.source ∈ 𝓝 x.1 :=
    e.open_source.mem_nhds (midpointRegularLocalHomeomorph_root_mem_source x)
  have hpreimage :
      (straightInterpolation Real.pi (1 / 2 : ℝ)) ⁻¹' targetBall ∈ 𝓝 x.1 := by
    have hcont : ContinuousAt
        (straightInterpolation Real.pi (1 / 2 : ℝ)) x.1 :=
      (continuous_straightInterpolation Real.pi (1 / 2 : ℝ)).continuousAt
    have hxmap : straightInterpolation Real.pi (1 / 2 : ℝ) x.1 = (1, 0) := x.2
    have htargetBall' : targetBall ∈
        𝓝 (straightInterpolation Real.pi (1 / 2 : ℝ) x.1) := by
      rw [hxmap]
      exact htargetBall
    exact hcont htargetBall'
  apply mem_of_superset (inter_mem hsource hpreimage)
  rintro z ⟨hzsource, hztarget⟩
  refine ⟨straightInterpolation Real.pi (1 / 2 : ℝ) z,
    htargetSubset hztarget, ?_⟩
  simpa [e, midpointRegularLocalHomeomorph_coe] using e.left_inv hzsource

private theorem exists_midpointRemotePhaseSafeRadius (i : ℕ × Bool) :
    ∃ ρ > 0,
      Metric.closedBall (midpointRemoteRegularPreimage i) ρ ⊆
        midpointRemotePhaseCell i ∩
          midpointRegularChartSource (midpointRemoteFiberPoint i) := by
  have hnhds : midpointRemotePhaseCell i ∩
      midpointRegularChartSource (midpointRemoteFiberPoint i) ∈
      𝓝 (midpointRemoteRegularPreimage i) :=
    inter_mem (midpointRemotePhaseCell_mem_nhds_root i)
      (midpointRemoteChartSource_mem_nhds_root i)
  rw [Metric.mem_nhds_iff] at hnhds
  rcases hnhds with ⟨r, hr, hrsub⟩
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro z hz
  exact hrsub (mem_ball'.2 ((mem_closedBall'.1 hz).trans_lt (half_lt_self hr)))

/-- Canonical pointwise radius.  No lower bound uniform in `i` is claimed. -/
def midpointRemotePhaseSafeRadius (i : ℕ × Bool) : ℝ :=
  Classical.choose (exists_midpointRemotePhaseSafeRadius i)

theorem midpointRemotePhaseSafeRadius_pos (i : ℕ × Bool) :
    0 < midpointRemotePhaseSafeRadius i :=
  (Classical.choose_spec (exists_midpointRemotePhaseSafeRadius i)).1

/-- The phase-safe local source is a compact ball shared by the literal cell
and the genuine IFT chart. -/
def midpointRemotePhaseSafeSource (i : ℕ × Bool) : Set (ℝ × ℝ) :=
  Metric.closedBall (midpointRemoteRegularPreimage i)
    (midpointRemotePhaseSafeRadius i)

theorem midpointRemotePhaseSafeSource_subset_cell_chart (i : ℕ × Bool) :
    midpointRemotePhaseSafeSource i ⊆
      midpointRemotePhaseCell i ∩
        midpointRegularChartSource (midpointRemoteFiberPoint i) :=
  (Classical.choose_spec (exists_midpointRemotePhaseSafeRadius i)).2

theorem measurableSet_midpointRemotePhaseSafeSource (i : ℕ × Bool) :
    MeasurableSet (midpointRemotePhaseSafeSource i) :=
  Metric.isClosed_closedBall.measurableSet

theorem isCompact_midpointRemotePhaseSafeSource (i : ℕ × Bool) :
    IsCompact (midpointRemotePhaseSafeSource i) :=
  ProperSpace.isCompact_closedBall _ _

/-! ## Compact target-separated envelopes for the two off-ball pieces -/

def midpointRemotePhaseOffBallEnvelope (i : ℕ × Bool) : Set (ℝ × ℝ) :=
  midpointRemoteClosedPhaseCell i \
    Metric.ball (midpointRemoteRegularPreimage i)
      (midpointRemotePhaseSafeRadius i)

def midpointRemoteChartOffBallEnvelope (i : ℕ × Bool) : Set (ℝ × ℝ) :=
  midpointRegularChartSource (midpointRemoteFiberPoint i) \
    Metric.ball (midpointRemoteRegularPreimage i)
      (midpointRemotePhaseSafeRadius i)

theorem isCompact_midpointRemotePhaseOffBallEnvelope (i : ℕ × Bool) :
    IsCompact (midpointRemotePhaseOffBallEnvelope i) :=
  (isCompact_midpointRemoteClosedPhaseCell i).diff Metric.isOpen_ball

theorem isCompact_midpointRemoteChartOffBallEnvelope (i : ℕ × Bool) :
    IsCompact (midpointRemoteChartOffBallEnvelope i) :=
  (isCompact_midpointRegularChartSource (midpointRemoteFiberPoint i)).diff
    Metric.isOpen_ball

theorem midpointRemotePhaseOffBallEnvelope_avoids_fiber
    (i : ℕ × Bool) {z : ℝ × ℝ}
    (hz : z ∈ midpointRemotePhaseOffBallEnvelope i) :
    straightInterpolation Real.pi (1 / 2 : ℝ) z ≠ midpointFixedTarget := by
  intro htarget
  have hfiber : z ∈ midpointPiFiber := by
    simpa [midpointPiFiber, midpointFixedTarget] using htarget
  have hzroot := midpointRemoteClosedPhaseCell_fiber_unique i hz.1 hfiber
  apply hz.2
  rw [hzroot]
  exact mem_ball_self (midpointRemotePhaseSafeRadius_pos i)

theorem midpointRemoteChartOffBallEnvelope_avoids_fiber
    (i : ℕ × Bool) {z : ℝ × ℝ}
    (hz : z ∈ midpointRemoteChartOffBallEnvelope i) :
    straightInterpolation Real.pi (1 / 2 : ℝ) z ≠ midpointFixedTarget := by
  intro htarget
  have hrootSafe : midpointRemoteRegularPreimage i ∈
      midpointRemotePhaseSafeSource i := by
    exact mem_closedBall_self (le_of_lt (midpointRemotePhaseSafeRadius_pos i))
  have hrootChart :=
    (midpointRemotePhaseSafeSource_subset_cell_chart i hrootSafe).2
  have hrootTarget : straightInterpolation Real.pi (1 / 2 : ℝ)
      (midpointRemoteRegularPreimage i) = midpointFixedTarget := by
    change midpointRemoteRegularPreimage i ∈ midpointPiFiber
    exact (midpointRemoteRegularPreimage_spec i).1
  have hzroot := straightInterpolation_injOn_midpointRegularChartSource
    (midpointRemoteFiberPoint i) hz.1 hrootChart
      (htarget.trans hrootTarget.symm)
  apply hz.2
  rw [hzroot]
  exact mem_ball_self (midpointRemotePhaseSafeRadius_pos i)

private theorem scalar_setIntegral_tendsto_zero_of_subset_compact
    {L K : Set (ℝ × ℝ)}
    (_hL : MeasurableSet L) (hK : IsCompact K) (hLK : L ⊆ K)
    (havoid : ∀ z ∈ K,
      straightInterpolation Real.pi (1 / 2 : ℝ) z ≠ midpointFixedTarget) :
    Tendsto
      (fun epsilon : ℝ =>
        ∫ z in L, midpointActualSourceKernel (epsilon ^ 2) z
          ∂standardGaussianMeasure)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  by_cases hKne : K.Nonempty
  · have hupperT := compactTargetSeparatedSourceIntegral_tendsto_zero
      hK hKne havoid
    apply squeeze_zero'
    · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
      exact integral_nonneg_of_ae
        (Filter.Eventually.of_forall fun z => by
          unfold midpointActualSourceKernel
          exact additiveGaussianKernelReal_nonneg
            (ouPosteriorVariance_pos (sq_pos_of_pos hepsilon) (by norm_num))
            _ _)
    · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
      apply setIntegral_mono_set
        (integrable_midpointActualSourceKernel
          (sq_pos_of_pos hepsilon)).integrableOn
      · exact Filter.Eventually.of_forall fun z => by
          unfold midpointActualSourceKernel
          exact additiveGaussianKernelReal_nonneg
            (ouPosteriorVariance_pos (sq_pos_of_pos hepsilon) (by norm_num))
            _ _
      · exact Filter.Eventually.of_forall fun z hz => hLK hz
    · exact hupperT
  · have hKempty : K = ∅ := not_nonempty_iff_eq_empty.mp hKne
    have hLempty : L = ∅ := by
      rw [hKempty] at hLK
      exact subset_empty_iff.mp hLK
    simp [hLempty]

private theorem vector_setIntegral_tendsto_zero_of_subset_compact
    {L K : Set (ℝ × ℝ)}
    (hL : MeasurableSet L) (hK : IsCompact K) (hLK : L ⊆ K)
    (havoid : ∀ z ∈ K,
      straightInterpolation Real.pi (1 / 2 : ℝ) z ≠ midpointFixedTarget) :
    Tendsto
      (fun epsilon : ℝ =>
        ∫ z in L, midpointActualSourceNumeratorIntegrand (epsilon ^ 2) z
          ∂standardGaussianMeasure)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  by_cases hKne : K.Nonempty
  · obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn
      continuous_midpointConditionalResponse.continuousOn
    let C : ℝ := max C0 0
    have hC : 0 ≤ C := le_max_right _ _
    have hresponse : ∀ z ∈ K, ‖midpointConditionalResponse z‖ ≤ C := by
      intro z hz
      exact (hC0 z hz).trans (le_max_left _ _)
    have hscalar := compactTargetSeparatedSourceIntegral_tendsto_zero
      hK hKne havoid
    have hscaled : Tendsto
        (fun epsilon : ℝ => C *
          ∫ z in K, midpointActualSourceKernel (epsilon ^ 2) z
            ∂standardGaussianMeasure)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [mul_zero] using hscalar.const_mul C
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
      have hkernelInt := integrable_midpointActualSourceKernel
        (sq_pos_of_pos hepsilon)
      have hg : IntegrableOn
          (fun z => C * midpointActualSourceKernel (epsilon ^ 2) z) L
          standardGaussianMeasure :=
        (hkernelInt.const_mul C).integrableOn
      calc
        ‖∫ z in L, midpointActualSourceNumeratorIntegrand (epsilon ^ 2) z
            ∂standardGaussianMeasure‖ ≤
            ∫ z in L, C * midpointActualSourceKernel (epsilon ^ 2) z
              ∂standardGaussianMeasure := by
          apply norm_integral_le_of_norm_le hg
          filter_upwards [ae_restrict_mem hL] with z hz
          unfold midpointActualSourceNumeratorIntegrand
          rw [norm_smul, Real.norm_eq_abs]
          have hkernel0 : 0 ≤ midpointActualSourceKernel (epsilon ^ 2) z := by
            unfold midpointActualSourceKernel
            exact additiveGaussianKernelReal_nonneg
              (ouPosteriorVariance_pos (sq_pos_of_pos hepsilon) (by norm_num))
              _ _
          rw [abs_of_nonneg hkernel0]
          simpa [mul_comm] using
            mul_le_mul_of_nonneg_right (hresponse z (hLK hz)) hkernel0
        _ ≤ ∫ z in K, C * midpointActualSourceKernel (epsilon ^ 2) z
              ∂standardGaussianMeasure := by
          apply setIntegral_mono_set (hkernelInt.const_mul C).integrableOn
          · exact Filter.Eventually.of_forall fun z =>
              mul_nonneg hC (by
                unfold midpointActualSourceKernel
                exact additiveGaussianKernelReal_nonneg
                  (ouPosteriorVariance_pos (sq_pos_of_pos hepsilon)
                    (by norm_num)) _ _)
          · exact Filter.Eventually.of_forall fun z hz => hLK hz
        _ = C * ∫ z in K, midpointActualSourceKernel (epsilon ^ 2) z
              ∂standardGaussianMeasure := by
          rw [MeasureTheory.integral_const_mul]
    · exact hscaled
  · have hKempty : K = ∅ := not_nonempty_iff_eq_empty.mp hKne
    have hLempty : L = ∅ := by
      rw [hKempty] at hLK
      exact subset_empty_iff.mp hLK
    simp [hLempty]

theorem midpointRemotePhaseCellOffSafe_scalar_tendsto_zero
    (i : ℕ × Bool) :
    Tendsto
      (fun epsilon : ℝ =>
        ∫ z in midpointRemotePhaseCell i \
            midpointRemotePhaseSafeSource i,
          midpointActualSourceKernel (epsilon ^ 2) z
            ∂standardGaussianMeasure)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply scalar_setIntegral_tendsto_zero_of_subset_compact
    (measurableSet_midpointRemotePhaseCell i |>.diff
      (measurableSet_midpointRemotePhaseSafeSource i))
    (isCompact_midpointRemotePhaseOffBallEnvelope i)
  · rintro z ⟨hzcell, hzsafe⟩
    refine ⟨midpointRemotePhaseCell_subset_closed i hzcell, ?_⟩
    intro hzball
    exact hzsafe (Metric.ball_subset_closedBall hzball)
  · exact fun z hz => midpointRemotePhaseOffBallEnvelope_avoids_fiber i hz

theorem midpointRemotePhaseCellOffSafe_vector_tendsto_zero
    (i : ℕ × Bool) :
    Tendsto
      (fun epsilon : ℝ =>
        ∫ z in midpointRemotePhaseCell i \
            midpointRemotePhaseSafeSource i,
          midpointActualSourceNumeratorIntegrand (epsilon ^ 2) z
            ∂standardGaussianMeasure)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply vector_setIntegral_tendsto_zero_of_subset_compact
    (measurableSet_midpointRemotePhaseCell i |>.diff
      (measurableSet_midpointRemotePhaseSafeSource i))
    (isCompact_midpointRemotePhaseOffBallEnvelope i)
  · rintro z ⟨hzcell, hzsafe⟩
    refine ⟨midpointRemotePhaseCell_subset_closed i hzcell, ?_⟩
    intro hzball
    exact hzsafe (Metric.ball_subset_closedBall hzball)
  · exact fun z hz => midpointRemotePhaseOffBallEnvelope_avoids_fiber i hz

theorem midpointRemoteChartOffSafe_scalar_tendsto_zero
    (i : ℕ × Bool) :
    Tendsto
      (fun epsilon : ℝ =>
        ∫ z in midpointRegularChartSource (midpointRemoteFiberPoint i) \
            midpointRemotePhaseSafeSource i,
          midpointActualSourceKernel (epsilon ^ 2) z
            ∂standardGaussianMeasure)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply scalar_setIntegral_tendsto_zero_of_subset_compact
    ((isCompact_midpointRegularChartSource
      (midpointRemoteFiberPoint i)).measurableSet.diff
        (measurableSet_midpointRemotePhaseSafeSource i))
    (isCompact_midpointRemoteChartOffBallEnvelope i)
  · rintro z ⟨hzchart, hzsafe⟩
    refine ⟨hzchart, ?_⟩
    intro hzball
    exact hzsafe (Metric.ball_subset_closedBall hzball)
  · exact fun z hz => midpointRemoteChartOffBallEnvelope_avoids_fiber i hz

theorem midpointRemoteChartOffSafe_vector_tendsto_zero
    (i : ℕ × Bool) :
    Tendsto
      (fun epsilon : ℝ =>
        ∫ z in midpointRegularChartSource (midpointRemoteFiberPoint i) \
            midpointRemotePhaseSafeSource i,
          midpointActualSourceNumeratorIntegrand (epsilon ^ 2) z
            ∂standardGaussianMeasure)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply vector_setIntegral_tendsto_zero_of_subset_compact
    ((isCompact_midpointRegularChartSource
      (midpointRemoteFiberPoint i)).measurableSet.diff
        (measurableSet_midpointRemotePhaseSafeSource i))
    (isCompact_midpointRemoteChartOffBallEnvelope i)
  · rintro z ⟨hzchart, hzsafe⟩
    refine ⟨hzchart, ?_⟩
    intro hzball
    exact hzsafe (Metric.ball_subset_closedBall hzball)
  · exact fun z hz => midpointRemoteChartOffBallEnvelope_avoids_fiber i hz

/-! ## The genuine phase-cell remainders -/

theorem midpointRemotePhaseCellScalarRemainder_sq_tendsto_zero
    (i : ℕ × Bool) :
    Tendsto
      (fun epsilon : ℝ =>
        midpointRemotePhaseCellScalarRemainder (epsilon ^ 2) i)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have ht := (midpointRemotePhaseCellOffSafe_scalar_tendsto_zero i).sub
    (midpointRemoteChartOffSafe_scalar_tendsto_zero i)
  have ht0 : Tendsto
      (fun epsilon : ℝ =>
        (∫ z in midpointRemotePhaseCell i \
            midpointRemotePhaseSafeSource i,
          midpointActualSourceKernel (epsilon ^ 2) z
            ∂standardGaussianMeasure) -
        ∫ z in midpointRegularChartSource (midpointRemoteFiberPoint i) \
            midpointRemotePhaseSafeSource i,
          midpointActualSourceKernel (epsilon ^ 2) z
            ∂standardGaussianMeasure)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by simpa using ht
  apply ht0.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  have hInt := integrable_midpointActualSourceKernel (sq_pos_of_pos hepsilon)
  have hsafeCell := (midpointRemotePhaseSafeSource_subset_cell_chart i)
  have hcellDiff := setIntegral_sdiff
    (measurableSet_midpointRemotePhaseSafeSource i) hInt.integrableOn
    (fun z hz => (hsafeCell hz).1)
  have hchartDiff := setIntegral_sdiff
    (measurableSet_midpointRemotePhaseSafeSource i) hInt.integrableOn
    (fun z hz => (hsafeCell hz).2)
  rw [hcellDiff, hchartDiff]
  unfold midpointRemotePhaseCellScalarRemainder
    midpointRemotePhaseCellSourceIntegral
  rw [midpointRemoteLocalSourceIntegral_eq_setIntegral]
  ring

theorem midpointRemotePhaseCellVectorRemainder_sq_tendsto_zero
    (i : ℕ × Bool) :
    Tendsto
      (fun epsilon : ℝ =>
        midpointRemotePhaseCellVectorRemainder (epsilon ^ 2) i)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have ht := (midpointRemotePhaseCellOffSafe_vector_tendsto_zero i).sub
    (midpointRemoteChartOffSafe_vector_tendsto_zero i)
  have ht0 : Tendsto
      (fun epsilon : ℝ =>
        (∫ z in midpointRemotePhaseCell i \
            midpointRemotePhaseSafeSource i,
          midpointActualSourceNumeratorIntegrand (epsilon ^ 2) z
            ∂standardGaussianMeasure) -
        ∫ z in midpointRegularChartSource (midpointRemoteFiberPoint i) \
            midpointRemotePhaseSafeSource i,
          midpointActualSourceNumeratorIntegrand (epsilon ^ 2) z
            ∂standardGaussianMeasure)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by simpa using ht
  apply ht0.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  have hInt := integrable_midpointActualSourceNumeratorIntegrand
    (sq_pos_of_pos hepsilon)
  have hsafeCell := (midpointRemotePhaseSafeSource_subset_cell_chart i)
  have hcellDiff := setIntegral_sdiff
    (measurableSet_midpointRemotePhaseSafeSource i) hInt.integrableOn
    (fun z hz => (hsafeCell hz).1)
  have hchartDiff := setIntegral_sdiff
    (measurableSet_midpointRemotePhaseSafeSource i) hInt.integrableOn
    (fun z hz => (hsafeCell hz).2)
  rw [hcellDiff, hchartDiff]
  unfold midpointRemotePhaseCellVectorRemainder
    midpointRemotePhaseCellSourceNumerator
  rw [midpointRemoteLocalSourceNumerator_eq_setIntegral]
  abel

private theorem tendsto_sqrt_nhdsGT_zero :
    Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hcont : ContinuousAt Real.sqrt (0 : ℝ) :=
      Real.continuous_sqrt.continuousAt
    simpa using hcont.tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)
  · filter_upwards [self_mem_nhdsWithin] with c hc
    exact Real.sqrt_pos.2 hc

/-- The scalar phase-cell remainder vanishes in the original positive
refresh parameter, not only along a named square subsequence. -/
theorem midpointRemotePhaseCellScalarRemainder_tendsto_zero
    (i : ℕ × Bool) :
    Tendsto
      (fun c : ℝ => midpointRemotePhaseCellScalarRemainder c i)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have ht := (midpointRemotePhaseCellScalarRemainder_sq_tendsto_zero i).comp
    tendsto_sqrt_nhdsGT_zero
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with c hc
  simp only [Function.comp_apply, Real.sq_sqrt hc.le]

/-- The vector phase-cell remainder obeys the same original-parameter
statement. -/
theorem midpointRemotePhaseCellVectorRemainder_tendsto_zero
    (i : ℕ × Bool) :
    Tendsto
      (fun c : ℝ => midpointRemotePhaseCellVectorRemainder c i)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have ht := (midpointRemotePhaseCellVectorRemainder_sq_tendsto_zero i).comp
    tendsto_sqrt_nhdsGT_zero
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with c hc
  simp only [Function.comp_apply, Real.sq_sqrt hc.le]

theorem midpointRemotePhaseCellSourceIntegral_tendsto
    (i : ℕ × Bool) :
    Tendsto (fun c : ℝ => midpointRemotePhaseCellSourceIntegral c i)
      (𝓝[>] (0 : ℝ)) (𝓝 (midpointRemoteBranchWeight i)) :=
  midpointRemotePhaseCellSourceIntegral_tendsto_of_remainder i
    (midpointRemotePhaseCellScalarRemainder_tendsto_zero i)

theorem midpointRemotePhaseCellSourceNumerator_tendsto
    (i : ℕ × Bool) :
    Tendsto (fun c : ℝ => midpointRemotePhaseCellSourceNumerator c i)
      (𝓝[>] (0 : ℝ)) (𝓝 (midpointRemoteBranchNumerator i)) :=
  midpointRemotePhaseCellSourceNumerator_tendsto_of_remainder i
    (midpointRemotePhaseCellVectorRemainder_tendsto_zero i)

/-! ## Why a Gaussian-tail-only simultaneous bound is insufficient -/

/-- If the likelihood exponential is discarded, the exact planar kernel
height has no uniform bound as refresh vanishes.  Thus the Gaussian mass of a
phase annulus, even though summable in the phase index, cannot by itself
provide the simultaneous prelimit majorant: a valid proof must retain the
root-scale output coercivity and its Jacobian cancellation. -/
theorem no_uniform_positive_refresh_kernel_height :
    ¬ ∃ C : ℝ, ∀ c ∈ Ioc (0 : ℝ) 1,
      2 / (Real.pi * c) ≤ C := by
  rintro ⟨C, hC⟩
  let c : ℝ := 1 / (Real.pi * (|C| + 1))
  have hden : 0 < Real.pi * (|C| + 1) := by positivity
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hc1 : c ≤ 1 := by
    dsimp [c]
    rw [div_le_one hden]
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have habs : 0 ≤ |C| := abs_nonneg C
    nlinarith
  have h := hC c ⟨hc, hc1⟩
  have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have habs1 : |C| + 1 ≠ 0 := ne_of_gt (by positivity)
  dsimp [c] at h
  field_simp [hpi0, habs1] at h
  have hCabs : C ≤ |C| := le_abs_self C
  nlinarith [abs_nonneg C]

/-! ## The moderate-noise half of the simultaneous estimate

The kernel-height obstruction is relevant only when `c` is smaller than the
inverse phase scale.  Above that scale, the exact Gaussian annular tail does
give a polynomial-geometric majorant.  This is not the forbidden shortcut:
it is one half of a two-regime proof, and the theorem below makes the missing
small-noise Jacobian half explicit.
-/

def midpointRemoteModerateScalarMajorant (i : ℕ × Bool) : ℝ :=
  2 * (i.1 + 1) * midpointRemoteBranchWeightMajorant i

def midpointRemoteModerateVectorMajorant (i : ℕ × Bool) : ℝ :=
  (26 + 8 * i.1) * midpointRemoteModerateScalarMajorant i

/-- Exact radial derivative of the zero-noise midpoint output energy.  This
identity is the one-dimensional form of the planar Jacobian formula below;
keeping both statements explicit lets the proof use real-variable
monotonicity before lifting back to the planar map. -/
theorem hasDerivAt_midpointRadialEnergy (R : ℝ) :
    HasDerivAt midpointRadialEnergy
      (Real.cos (Real.pi * (R - 4) / 2) ^ 2 -
        Real.pi * R / 2 * Real.sin (Real.pi * (R - 4))) R := by
  let u : ℝ := Real.pi * (R - 4) / 2
  have hu0 := ((hasDerivAt_id R).sub_const 4).mul_const (Real.pi / 2)
  have hu : HasDerivAt (fun S : ℝ => Real.pi * (S - 4) / 2)
      (Real.pi / 2) R := by
    have hu1 : HasDerivAt (fun S : ℝ => (S - 4) * (Real.pi / 2))
        (Real.pi / 2) R := by
      simpa only [id_eq, one_mul] using hu0
    refine hu1.congr_of_eventuallyEq ?_
    filter_upwards
    intro S
    ring
  have hc0 := (Real.hasDerivAt_cos u).comp R hu
  have hc : HasDerivAt
      (fun S : ℝ => Real.cos (Real.pi * (S - 4) / 2))
      (-Real.sin u * (Real.pi / 2)) R := by
    exact hc0.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  have hp0 := (hasDerivAt_id R).mul (hc.pow 2)
  have hp1 : HasDerivAt midpointRadialEnergy
      (1 * ((fun S : ℝ => Real.cos (Real.pi * (S - 4) / 2)) ^ 2) R +
        id R * (2 * Real.cos (Real.pi * (R - 4) / 2) ^ (2 - 1) *
          (-Real.sin u * (Real.pi / 2)))) R := by
    refine hp0.congr_of_eventuallyEq ?_
    filter_upwards
    intro S
    rfl
  have hp : HasDerivAt midpointRadialEnergy
      (Real.cos (Real.pi * (R - 4) / 2) ^ 2 +
        R * (2 * Real.cos (Real.pi * (R - 4) / 2) *
          (-Real.sin u * (Real.pi / 2)))) R := by
    simpa only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub,
      pow_one, one_mul] using hp1
  have hdouble : Real.sin (Real.pi * (R - 4)) =
      2 * Real.sin u * Real.cos u := by
    rw [show Real.pi * (R - 4) = 2 * u by dsimp [u]; ring,
      Real.sin_two_mul]
  convert hp using 1
  rw [hdouble]
  ring

/-- Uniform transversality on a fixed output-energy band around the target.
This is stronger than pointwise regularity at the roots and, crucially, is
independent of the phase index.  It follows from the exact identity
`oscillatoryTerm² = π² E (R-E)` and not from an IFT radius. -/
theorem two_lt_abs_midpoint_jacobian_of_energy_band
    {z : ℝ × ℝ}
    (hR : 4 ≤ radiusSquared z)
    (hElo : (1 / 2 : ℝ) ≤ midpointRadialEnergy (radiusSquared z))
    (hEhi : midpointRadialEnergy (radiusSquared z) ≤ 3 / 2) :
    2 < |(straightInterpolationDerivative Real.pi (1 / 2 : ℝ) z).det| := by
  let R : ℝ := radiusSquared z
  let u : ℝ := Real.pi * (R - 4) / 2
  let E : ℝ := midpointRadialEnergy R
  let a : ℝ := Real.cos u ^ 2
  let b : ℝ := Real.pi * R / 2 * Real.sin (Real.pi * (R - 4))
  have hR0 : 0 ≤ R := by dsimp [R]; linarith
  have hE : E = R * a := by
    simp only [E, midpointRadialEnergy, a, u]
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hE0 : 0 ≤ E := by dsimp [E, midpointRadialEnergy]; positivity
  have hcircle := Real.sin_sq_add_cos_sq u
  have hsinDouble :
      Real.sin (Real.pi * (R - 4)) ^ 2 = 4 * a * (1 - a) := by
    have hphase : Real.pi * (R - 4) = 2 * u := by
      dsimp [u]
      ring
    rw [hphase, Real.sin_two_mul]
    dsimp [a]
    nlinarith
  have hbSq : b ^ 2 = Real.pi ^ 2 * E * (R - E) := by
    calc
      b ^ 2 = Real.pi ^ 2 * R ^ 2 / 4 *
          Real.sin (Real.pi * (R - 4)) ^ 2 := by
        dsimp [b]
        ring
      _ = Real.pi ^ 2 * R ^ 2 / 4 * (4 * a * (1 - a)) := by
        rw [hsinDouble]
      _ = Real.pi ^ 2 * E * (R - E) := by
        rw [hE]
        ring
  have hER : E ≤ R := by
    rw [hE]
    have ha1 : a ≤ 1 := by
      dsimp [a]
      nlinarith [sq_nonneg (Real.sin u)]
    nlinarith
  have hRminusE : (5 / 2 : ℝ) ≤ R - E := by
    dsimp [R, E] at hR hElo hEhi ⊢
    linarith
  have hpiSq : 9 < Real.pi ^ 2 := by
    nlinarith [Real.pi_gt_three, Real.pi_pos]
  have hbSqLarge : 9 < b ^ 2 := by
    rw [hbSq]
    have hprod : (5 / 4 : ℝ) ≤ E * (R - E) := by
      have hRminus0 : 0 ≤ R - E := by linarith
      nlinarith [mul_le_mul hElo hRminusE (by norm_num) hE0]
    have hprod0 : 0 < E * (R - E) := by positivity
    nlinarith [mul_lt_mul_of_pos_right hpiSq hprod0]
  have hbAbs : 3 < |b| := by
    rw [← sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 3) (abs_nonneg b), sq_abs]
    norm_num
    exact hbSqLarge
  have haUpper : a ≤ 3 / 8 := by
    have hEa : R * a ≤ 3 / 2 := by
      rw [← hE]
      exact hEhi
    nlinarith [mul_le_mul_of_nonneg_right hR ha0]
  rw [midpoint_pi_jacobian_det_eq_radial_expression]
  change 2 < |a - b|
  by_contra hnot
  have hab : |a - b| ≤ 2 := le_of_not_gt hnot
  have hbTriangle : |b| ≤ |a| + |a - b| := by
    calc
      |b| = |a - (a - b)| := by congr 1; ring
      _ ≤ |a| + |a - b| := abs_sub _ _
  rw [abs_of_nonneg ha0] at hbTriangle
  linarith

/-- The doubled radial phase has nonnegative sine on a descending
half-period.  The statement records the periodic reduction explicitly,
rather than relying on an implicit trigonometric normalizer. -/
theorem sin_midpoint_descending_phase_nonneg
    {n : ℕ} {R : ℝ}
    (hR : R ∈ Icc (4 + 2 * n : ℝ) (5 + 2 * n : ℝ)) :
    0 ≤ Real.sin (Real.pi * (R - 4)) := by
  have hp := midpointDescendingPhase_mem hR
  have htwo : 0 ≤ 2 * midpointDescendingPhase n R ∧
      2 * midpointDescendingPhase n R ≤ Real.pi := by
    constructor <;> linarith [hp.1, hp.2]
  have hsin : 0 ≤ Real.sin (2 * midpointDescendingPhase n R) :=
    Real.sin_nonneg_of_nonneg_of_le_pi htwo.1 htwo.2
  have hphase : Real.pi * (R - 4) =
      2 * midpointDescendingPhase n R + (n : ℝ) * (2 * Real.pi) := by
    unfold midpointDescendingPhase
    ring
  rw [hphase, Real.sin_add_nat_mul_two_pi]
  exact hsin

/-- On the target-energy band, the descending branch is quantitatively
oriented: its radial derivative is smaller than `-2`.  This converts the
orientation-free Jacobian lower bound into the signed estimate needed by
one-dimensional monotonicity and later change of variables. -/
theorem deriv_midpointRadialEnergy_lt_neg_two_on_descending_energy_band
    {n : ℕ} {R : ℝ}
    (hR : R ∈ Icc (4 + 2 * n : ℝ) (5 + 2 * n : ℝ))
    (hElo : (1 / 2 : ℝ) ≤ midpointRadialEnergy R)
    (hEhi : midpointRadialEnergy R ≤ 3 / 2) :
    deriv midpointRadialEnergy R < -2 := by
  have hR4 : 4 ≤ R := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith [hR.1]
  let z : ℝ × ℝ := (Real.sqrt R, 0)
  have hR0 : 0 ≤ R := by linarith
  have hzR : radiusSquared z = R := by
    dsimp [z, radiusSquared]
    rw [Real.sq_sqrt hR0]
    ring
  have htrans := two_lt_abs_midpoint_jacobian_of_energy_band
    (z := z) (by rw [hzR]; exact hR4)
      (by rw [hzR]; exact hElo) (by rw [hzR]; exact hEhi)
  have hsin : 0 ≤ Real.sin (Real.pi * (R - 4)) :=
    sin_midpoint_descending_phase_nonneg hR
  have hdetUpper :
      Real.cos (Real.pi * (R - 4) / 2) ^ 2 -
        Real.pi * R / 2 * Real.sin (Real.pi * (R - 4)) ≤ 1 := by
    have hcircle := Real.sin_sq_add_cos_sq (Real.pi * (R - 4) / 2)
    have hcos1 : Real.cos (Real.pi * (R - 4) / 2) ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (Real.sin (Real.pi * (R - 4) / 2))]
    have hprod : 0 ≤ Real.pi * R / 2 *
        Real.sin (Real.pi * (R - 4)) := by positivity
    linarith
  rw [(hasDerivAt_midpointRadialEnergy R).deriv]
  rw [midpoint_pi_jacobian_det_eq_radial_expression, hzR] at htrans
  rcases (lt_abs.1 htrans) with hpositive | hnegative
  · linarith
  · linarith

/-! ## Cell-wise injectivity on the target-energy band

The descending radial energy is not monotone on its whole half-period.  To
avoid a false global-monotonicity shortcut, fix an energy level `q` and use a
tangent residual.  Its derivative is strictly positive between two alleged
roots, ruling out duplicated radii at every `q ∈ [1/2, 3/2]`.
-/

def descendingLevelResidual (q : ℝ) (n : ℕ) (R : ℝ) : ℝ :=
  Real.tan (midpointDescendingPhase n R) ^ 2 - (R / q - 1)

theorem descendingPhase_mem_Ioo_of_energy_eq
    {q : ℝ} (hqlo : (1 / 2 : ℝ) ≤ q) (hqhi : q ≤ 3 / 2)
    {n : ℕ} {R : ℝ}
    (hR : R ∈ Icc (4 + 2 * n : ℝ) (5 + 2 * n : ℝ))
    (hroot : midpointRadialEnergy R = q) :
    midpointDescendingPhase n R ∈ Ioo 0 (Real.pi / 2) := by
  have hp := midpointDescendingPhase_mem hR
  constructor
  · apply lt_of_le_of_ne hp.1
    intro hz
    rw [midpointRadialEnergy_eq_descendingPhase n, ← hz,
      Real.cos_zero] at hroot
    nlinarith [hR.1]
  · apply lt_of_le_of_ne hp.2
    intro hz
    rw [midpointRadialEnergy_eq_descendingPhase n, hz,
      Real.cos_pi_div_two] at hroot
    nlinarith

theorem descendingLevelResidual_eq_zero_of_energy_eq
    {q : ℝ} (hq : 0 < q) {n : ℕ} {R : ℝ}
    (hphase : midpointDescendingPhase n R ∈ Ioo 0 (Real.pi / 2))
    (hroot : midpointRadialEnergy R = q) :
    descendingLevelResidual q n R = 0 := by
  have hcospos := Real.cos_pos_of_mem_Ioo
    ⟨(by linarith [Real.pi_pos, hphase.1]), hphase.2⟩
  have hcircle := Real.sin_sq_add_cos_sq (midpointDescendingPhase n R)
  rw [midpointRadialEnergy_eq_descendingPhase n] at hroot
  unfold descendingLevelResidual
  rw [Real.tan_eq_sin_div_cos]
  field_simp
  nlinarith

theorem hasDerivAt_descendingLevelResidual
    {q : ℝ} {n : ℕ} {R : ℝ}
    (hcos : Real.cos (midpointDescendingPhase n R) ≠ 0) :
    HasDerivAt (descendingLevelResidual q n)
      (2 * Real.tan (midpointDescendingPhase n R) *
        (1 / Real.cos (midpointDescendingPhase n R) ^ 2 *
          (Real.pi / 2)) - 1 / q) R := by
  have htan := (Real.hasDerivAt_tan hcos).comp R
    (hasDerivAt_midpointDescendingPhase n R)
  have hraw := htan.pow 2 |>.sub ((hasDerivAt_id R).div_const q)
  have hraw0 : HasDerivAt
      ((Real.tan ∘ midpointDescendingPhase n) ^ 2 - fun x : ℝ => x / q)
      (2 * Real.tan (midpointDescendingPhase n R) *
        (1 / Real.cos (midpointDescendingPhase n R) ^ 2 *
          (Real.pi / 2)) - 1 / q) R := by
    simpa only [Function.comp_apply, id_eq, one_mul, Nat.cast_ofNat,
      Nat.reduceSub, pow_one] using hraw
  have hraw' : HasDerivAt
      (fun x : ℝ => Real.tan (midpointDescendingPhase n x) ^ 2 -
        (x / q - 1))
      (2 * Real.tan (midpointDescendingPhase n R) *
        (1 / Real.cos (midpointDescendingPhase n R) ^ 2 *
          (Real.pi / 2)) - 1 / q) R := by
    refine (hraw0.add_const 1).congr_of_eventuallyEq ?_
    filter_upwards
    intro x
    dsimp
    ring
  exact hraw'.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ => rfl)

theorem midpointRadialEnergy_descending_energyBand_unique
    (n : ℕ) {R S : ℝ}
    (hR : R ∈ Icc (4 + 2 * n : ℝ) (5 + 2 * n : ℝ))
    (hS : S ∈ Icc (4 + 2 * n : ℝ) (5 + 2 * n : ℝ))
    (hE : midpointRadialEnergy R = midpointRadialEnergy S)
    (hElo : (1 / 2 : ℝ) ≤ midpointRadialEnergy R)
    (hEhi : midpointRadialEnergy R ≤ 3 / 2) : R = S := by
  let q := midpointRadialEnergy R
  have hqlo : (1 / 2 : ℝ) ≤ q := hElo
  have hqhi : q ≤ 3 / 2 := hEhi
  have hq : 0 < q := lt_of_lt_of_le (by norm_num) hqlo
  have hRroot : midpointRadialEnergy R = q := rfl
  have hSroot : midpointRadialEnergy S = q := hE.symm
  have impossible {A B : ℝ}
      (hA : A ∈ Icc (4 + 2 * n : ℝ) (5 + 2 * n : ℝ))
      (hB : B ∈ Icc (4 + 2 * n : ℝ) (5 + 2 * n : ℝ))
      (hAroot : midpointRadialEnergy A = q)
      (hBroot : midpointRadialEnergy B = q)
      (hAB : A < B) : False := by
    have hpA := descendingPhase_mem_Ioo_of_energy_eq hqlo hqhi hA hAroot
    have hpB := descendingPhase_mem_Ioo_of_energy_eq hqlo hqhi hB hBroot
    have hresA := descendingLevelResidual_eq_zero_of_energy_eq hq hpA hAroot
    have hresB := descendingLevelResidual_eq_zero_of_energy_eq hq hpB hBroot
    have htanA_relation :
        q * Real.tan (midpointDescendingPhase n A) ^ 2 = A - q := by
      unfold descendingLevelResidual at hresA
      field_simp at hresA
      nlinarith
    have htanA_one : 1 < Real.tan (midpointDescendingPhase n A) := by
      have htanApos := Real.tan_pos_of_pos_of_lt_pi_div_two hpA.1 hpA.2
      have htanA_sq : 1 < Real.tan (midpointDescendingPhase n A) ^ 2 := by
        by_contra hnot
        have hsquare_le : Real.tan (midpointDescendingPhase n A) ^ 2 ≤ 1 :=
          le_of_not_gt hnot
        have hmul := mul_le_mul_of_nonneg_left hsquare_le hq.le
        nlinarith [hA.1]
      nlinarith
    have hcontinuous : ContinuousOn (descendingLevelResidual q n) (Icc A B) := by
      intro X hX
      have hXband : X ∈ Icc (4 + 2 * n : ℝ) (5 + 2 * n : ℝ) :=
        ⟨hA.1.trans hX.1, hX.2.trans hB.2⟩
      have hpX := midpointDescendingPhase_mem hXband
      have hphase_le : midpointDescendingPhase n X ≤ midpointDescendingPhase n B :=
        midpointDescendingPhase_mono hX.2
      have hpXlt : midpointDescendingPhase n X < Real.pi / 2 :=
        hphase_le.trans_lt hpB.2
      have hcospos := Real.cos_pos_of_mem_Ioo
        ⟨(by linarith [Real.pi_pos, hpX.1]), hpXlt⟩
      exact (hasDerivAt_descendingLevelResidual
        hcospos.ne').continuousAt.continuousWithinAt
    have hmono : StrictMonoOn (descendingLevelResidual q n) (Icc A B) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc A B) hcontinuous
      intro X hX
      rw [interior_Icc] at hX
      have hXband : X ∈ Icc (4 + 2 * n : ℝ) (5 + 2 * n : ℝ) :=
        ⟨hA.1.trans hX.1.le, hX.2.le.trans hB.2⟩
      have hpX := midpointDescendingPhase_mem hXband
      have hphase_lt : midpointDescendingPhase n X < midpointDescendingPhase n B :=
        midpointDescendingPhase_strictMono hX.2
      have hpXlt : midpointDescendingPhase n X < Real.pi / 2 :=
        hphase_lt.trans hpB.2
      have hcospos := Real.cos_pos_of_mem_Ioo
        ⟨(by linarith [Real.pi_pos, hpX.1]), hpXlt⟩
      rw [(hasDerivAt_descendingLevelResidual hcospos.ne').deriv]
      have hphase_ge : midpointDescendingPhase n A ≤ midpointDescendingPhase n X :=
        midpointDescendingPhase_mono hX.1.le
      have htan_ge : Real.tan (midpointDescendingPhase n A) ≤
          Real.tan (midpointDescendingPhase n X) :=
        Real.strictMonoOn_tan.monotoneOn
          ⟨(by linarith [Real.pi_pos, hpA.1]), hpA.2⟩
          ⟨(by linarith [Real.pi_pos, hpX.1]), hpXlt⟩ hphase_ge
      have htanX : 1 < Real.tan (midpointDescendingPhase n X) :=
        htanA_one.trans_le htan_ge
      have hcos_sq_pos : 0 < Real.cos (midpointDescendingPhase n X) ^ 2 :=
        sq_pos_of_pos hcospos
      have hcircle := Real.sin_sq_add_cos_sq (midpointDescendingPhase n X)
      have hcos_sq_le : Real.cos (midpointDescendingPhase n X) ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg (Real.sin (midpointDescendingPhase n X))]
      have hproduct : Real.cos (midpointDescendingPhase n X) ^ 2 <
          q * (Real.pi * Real.tan (midpointDescendingPhase n X)) := by
        have hpi_lt : Real.pi <
            Real.pi * Real.tan (midpointDescendingPhase n X) := by
          simpa only [mul_one] using
            (mul_lt_mul_of_pos_left htanX Real.pi_pos)
        have hpt : 3 < Real.pi * Real.tan (midpointDescendingPhase n X) :=
          Real.pi_gt_three.trans hpi_lt
        have hpt0 : 0 ≤ Real.pi * Real.tan (midpointDescendingPhase n X) :=
          le_trans (by norm_num) hpt.le
        have hqpt := mul_le_mul_of_nonneg_right hqlo hpt0
        nlinarith
      have hsimplify :
          2 * Real.tan (midpointDescendingPhase n X) *
              (1 / Real.cos (midpointDescendingPhase n X) ^ 2 *
                (Real.pi / 2)) - 1 / q =
            Real.pi * Real.tan (midpointDescendingPhase n X) /
              Real.cos (midpointDescendingPhase n X) ^ 2 - 1 / q := by
        field_simp
      rw [hsimplify, sub_pos]
      rw [div_lt_div_iff₀ hq hcos_sq_pos]
      simpa [mul_comm, mul_left_comm, mul_assoc] using hproduct
    have hstrict := hmono ⟨le_rfl, hAB.le⟩ ⟨hAB.le, le_rfl⟩ hAB
    rw [hresA, hresB] at hstrict
    exact lt_irrefl 0 hstrict
  by_contra hne
  rcases lt_or_gt_of_ne hne with hRS | hSR
  · exact impossible hR hS hRroot hSroot hRS
  · exact impossible hS hR hSroot hRroot hSR

/-- At positive radial output energy, equality of the planar midpoint output
and equality of source radii force equality of the source points. -/
theorem midpointInterpolation_injective_of_radiusSquared_eq_of_positive_energy
    {x y : ℝ × ℝ}
    (hxy : midpointInterpolation Real.pi x = midpointInterpolation Real.pi y)
    (hradius : radiusSquared x = radiusSquared y)
    (henergy : 0 < midpointRadialEnergy (radiusSquared x)) : x = y := by
  let R := radiusSquared x
  let θ := Real.pi * (R - 4)
  let u := θ / 2
  have hlevel : midpointRadialEnergy R = R * Real.cos u ^ 2 := by
    simp only [midpointRadialEnergy, R, θ, u]
  have hcos_sq_pos : 0 < Real.cos u ^ 2 := by
    have hnonneg := sq_nonneg (Real.cos u)
    by_contra hnot
    have hz : Real.cos u ^ 2 = 0 :=
      le_antisymm (le_of_not_gt hnot) hnonneg
    rw [hlevel, hz, mul_zero] at henergy
    exact (lt_irrefl 0 henergy).elim
  have hdouble := Real.cos_two_mul u
  have htwo : 2 * u = θ := by
    dsimp [u]
    ring
  rw [htwo] at hdouble
  have hcircle := Real.sin_sq_add_cos_sq θ
  have hmatrix_pos : 0 < (1 + Real.cos θ) ^ 2 + Real.sin θ ^ 2 := by
    nlinarith
  have hfirst := congrArg Prod.fst hxy
  have hsecond := congrArg Prod.snd hxy
  unfold midpointInterpolation affineRadialTwist radialTwist at hfirst hsecond
  simp [rotate, affineProfile, hradius] at hfirst hsecond
  have htheta : Real.pi * (radiusSquared y - 4) = θ := by
    dsimp [θ, R]
    rw [← hradius]
  rw [htheta] at hfirst hsecond
  apply Prod.ext
  · have hxprod :
        ((1 + Real.cos θ) ^ 2 + Real.sin θ ^ 2) * (x.1 - y.1) = 0 := by
      linear_combination
        (1 + Real.cos θ) * hfirst + Real.sin θ * hsecond
    rcases mul_eq_zero.mp hxprod with hbad | hgood
    · exact (hmatrix_pos.ne' hbad).elim
    · exact sub_eq_zero.mp hgood
  · have hyprod :
        ((1 + Real.cos θ) ^ 2 + Real.sin θ ^ 2) * (x.2 - y.2) = 0 := by
      linear_combination
        (-Real.sin θ) * hfirst + (1 + Real.cos θ) * hsecond
    rcases mul_eq_zero.mp hyprod with hbad | hgood
    · exact (hmatrix_pos.ne' hbad).elim
    · exact sub_eq_zero.mp hgood

/-- The literal phase-cell portion whose zero-noise output energy lies in a
fixed neighborhood of the observed target energy. -/
def midpointPhaseCellTargetEnergyBand (i : ℕ × Bool) : Set (ℝ × ℝ) :=
  {z | z ∈ midpointRemotePhaseCell i ∧
    midpointRadialEnergy (radiusSquared z) ∈ Icc (1 / 2 : ℝ) (3 / 2 : ℝ)}

theorem measurableSet_midpointPhaseCellTargetEnergyBand (i : ℕ × Bool) :
    MeasurableSet (midpointPhaseCellTargetEnergyBand i) := by
  have hradius : Continuous radiusSquared := by
    unfold radiusSquared
    fun_prop
  have henergy : Continuous (fun z : ℝ × ℝ =>
      midpointRadialEnergy (radiusSquared z)) :=
    continuous_midpointRadialEnergy.comp hradius
  exact (measurableSet_midpointRemotePhaseCell i).inter
    (measurableSet_Icc.preimage henergy.measurable)

/-- The complete zero-noise midpoint map is injective on each target-energy
portion of a literal half-period cell. -/
theorem straightInterpolation_injOn_midpointPhaseCellTargetEnergyBand
    (i : ℕ × Bool) :
    Set.InjOn (straightInterpolation Real.pi (1 / 2 : ℝ))
      (midpointPhaseCellTargetEnergyBand i) := by
  intro x hx y hy hxy
  have hmid : midpointInterpolation Real.pi x = midpointInterpolation Real.pi y := by
    rw [← straightInterpolation_half_eq_midpointInterpolation,
      ← straightInterpolation_half_eq_midpointInterpolation]
    exact hxy
  have hE := congrArg radiusSquared hmid
  rw [radiusSquared_midpointInterpolation_pi,
    radiusSquared_midpointInterpolation_pi] at hE
  have hradius : radiusSquared x = radiusSquared y := by
    rcases i with ⟨n, b⟩
    cases b
    · have hxband : radiusSquared x ∈
          Icc (4 + 2 * (n : ℝ)) (5 + 2 * (n : ℝ)) := by
        have hxcell := hx.1
        change radiusSquared x ∈
          Ico (4 + (midpointRemotePhaseOrdinal (n, false) : ℝ))
            (5 + (midpointRemotePhaseOrdinal (n, false) : ℝ)) at hxcell
        simp only [midpointRemotePhaseOrdinal, Bool.false_eq_true,
          ↓reduceIte, add_zero, Nat.cast_mul] at hxcell
        exact ⟨hxcell.1, hxcell.2.le⟩
      have hyband : radiusSquared y ∈
          Icc (4 + 2 * (n : ℝ)) (5 + 2 * (n : ℝ)) := by
        have hycell := hy.1
        change radiusSquared y ∈
          Ico (4 + (midpointRemotePhaseOrdinal (n, false) : ℝ))
            (5 + (midpointRemotePhaseOrdinal (n, false) : ℝ)) at hycell
        simp only [midpointRemotePhaseOrdinal, Bool.false_eq_true,
          ↓reduceIte, add_zero, Nat.cast_mul] at hycell
        exact ⟨hycell.1, hycell.2.le⟩
      exact midpointRadialEnergy_descending_energyBand_unique n
        hxband hyband hE hx.2.1 hx.2.2
    · have hxcell := hx.1
      have hycell := hy.1
      have hxband : radiusSquared x ∈
          Icc (3 + 2 * ((n + 1 : ℕ) : ℝ))
            (4 + 2 * ((n + 1 : ℕ) : ℝ)) := by
        change radiusSquared x ∈
          Ico (4 + (midpointRemotePhaseOrdinal (n, true) : ℝ))
            (5 + (midpointRemotePhaseOrdinal (n, true) : ℝ)) at hxcell
        simp only [midpointRemotePhaseOrdinal, if_pos, Nat.cast_add,
          Nat.cast_mul, Nat.cast_ofNat] at hxcell
        push_cast at hxcell ⊢
        constructor <;> nlinarith [hxcell.1, hxcell.2]
      have hyband : radiusSquared y ∈
          Icc (3 + 2 * ((n + 1 : ℕ) : ℝ))
            (4 + 2 * ((n + 1 : ℕ) : ℝ)) := by
        change radiusSquared y ∈
          Ico (4 + (midpointRemotePhaseOrdinal (n, true) : ℝ))
            (5 + (midpointRemotePhaseOrdinal (n, true) : ℝ)) at hycell
        simp only [midpointRemotePhaseOrdinal, if_pos, Nat.cast_add,
          Nat.cast_mul, Nat.cast_ofNat] at hycell
        push_cast at hycell ⊢
        constructor <;> nlinarith [hycell.1, hycell.2]
      exact (strictMonoOn_midpointRadialEnergy_rising (n + 1)).injOn
        hxband hyband hE
  exact midpointInterpolation_injective_of_radiusSquared_eq_of_positive_energy
    hmid hradius (lt_of_lt_of_le (by norm_num) hx.2.1)

/-- Exact area formula on the full target-energy portion of one literal
phase cell.  Unlike the local-chart formula, the source set is independent
of an IFT radius and therefore suitable for a simultaneous phase estimate. -/
theorem integral_image_midpointPhaseCellTargetEnergyBand
    (i : ℕ × Bool) (g : ℝ × ℝ → ℝ) :
    ∫ y in straightInterpolation Real.pi (1 / 2 : ℝ) ''
          midpointPhaseCellTargetEnergyBand i, g y ∂volume =
      ∫ z in midpointPhaseCellTargetEnergyBand i,
        |(straightInterpolationDerivative Real.pi (1 / 2 : ℝ) z).det| •
          g (straightInterpolation Real.pi (1 / 2 : ℝ) z) ∂volume := by
  exact integral_image_eq_integral_abs_det_fderiv_smul volume
    (measurableSet_midpointPhaseCellTargetEnergyBand i)
    (fun z _ =>
      (hasFDerivAt_straightInterpolation Real.pi (1 / 2 : ℝ) z).hasFDerivWithinAt)
    (straightInterpolation_injOn_midpointPhaseCellTargetEnergyBand i) g

theorem midpointRemotePhaseCellGaussianMass_le_weightMajorant
    (i : ℕ × Bool) :
    (standardGaussianMeasure (midpointRemotePhaseCell i)).toReal ≤
      midpointRemoteBranchWeightMajorant i := by
  let R : ℝ := 4 + 2 * (i.1 : ℝ)
  have hR : 0 ≤ R := by
    dsimp [R]
    positivity
  have hsubset : midpointRemotePhaseCell i ⊆ closedRadialTail R := by
    intro z hz
    change R ≤ radiusSquared z
    have hord : (2 * i.1 : ℕ) ≤ midpointRemotePhaseOrdinal i := by
      unfold midpointRemotePhaseOrdinal
      split <;> omega
    have hordReal : (2 * (i.1 : ℝ)) ≤
        (midpointRemotePhaseOrdinal i : ℝ) := by exact_mod_cast hord
    exact hz.1.trans' (by dsimp [R]; linarith)
  have hmono :
      standardGaussianMeasure (midpointRemotePhaseCell i) ≤
        standardGaussianMeasure (closedRadialTail R) := measure_mono hsubset
  have htail := standardGaussianMeasure_closedRadialTail R hR
  have htailFinite : standardGaussianMeasure (closedRadialTail R) ≠ ⊤ := by
    rw [htail]
    exact ENNReal.ofReal_ne_top
  calc
    (standardGaussianMeasure (midpointRemotePhaseCell i)).toReal ≤
        (standardGaussianMeasure (closedRadialTail R)).toReal :=
      ENNReal.toReal_mono htailFinite hmono
    _ = Real.exp (-R / 2) := by
      rw [htail, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    _ = midpointRemoteBranchWeightMajorant i := by
      unfold midpointRemoteBranchWeightMajorant
      dsimp [R]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring

private theorem midpoint_variance_eq_quarter (c : ℝ) :
    ouPosteriorVariance c (1 / 2 : ℝ) = c / 4 := by
  unfold ouPosteriorVariance
  ring

theorem midpointActualSourceKernel_le_height
    {c : ℝ} (hc : 0 < c) (z : ℝ × ℝ) :
    midpointActualSourceKernel c z ≤ 2 / (Real.pi * c) := by
  have hv : 0 < ouPosteriorVariance c (1 / 2 : ℝ) :=
    ouPosteriorVariance_pos hc (by norm_num)
  have hk := additiveGaussianKernelReal_le_prefactor hv
    (ouContractedInterpolation Real.pi c (1 / 2 : ℝ) z) (1, 0)
  unfold midpointActualSourceKernel
  rw [midpoint_variance_eq_quarter]
  rw [midpoint_variance_eq_quarter] at hk
  calc
    additiveGaussianKernelReal (c / 4)
        (ouContractedInterpolation Real.pi c (1 / 2 : ℝ) z) (1, 0) ≤
        (2 * Real.pi * (c / 4))⁻¹ := hk
    _ = 2 / (Real.pi * c) := by
      field_simp [ne_of_gt hc, Real.pi_ne_zero]
      ring

theorem midpointRemotePhaseCellSourceIntegral_le_height_mass
    {c : ℝ} (hc : 0 < c) (i : ℕ × Bool) :
    midpointRemotePhaseCellSourceIntegral c i ≤
      (2 / (Real.pi * c)) *
        (standardGaussianMeasure (midpointRemotePhaseCell i)).toReal := by
  unfold midpointRemotePhaseCellSourceIntegral
  have hInt := integrable_midpointActualSourceKernel hc
  have hconst : IntegrableOn (fun _ : ℝ × ℝ => 2 / (Real.pi * c))
      (midpointRemotePhaseCell i) standardGaussianMeasure := integrableOn_const
  calc
    (∫ z in midpointRemotePhaseCell i, midpointActualSourceKernel c z
        ∂standardGaussianMeasure) ≤
        ∫ _z in midpointRemotePhaseCell i, 2 / (Real.pi * c)
          ∂standardGaussianMeasure := by
      apply setIntegral_mono_on hInt.integrableOn hconst
        (measurableSet_midpointRemotePhaseCell i)
      intro z _
      exact midpointActualSourceKernel_le_height hc z
    _ = (2 / (Real.pi * c)) *
        (standardGaussianMeasure (midpointRemotePhaseCell i)).toReal := by
      rw [setIntegral_const]
      simp [Measure.real, mul_comm]

/-- For `c` above the inverse phase scale, the true scalar cell integral has
a simultaneous polynomial-geometric bound. -/
theorem midpointRemotePhaseCellSourceIntegral_le_moderateMajorant
    {c : ℝ} (hc : 0 < c) (i : ℕ × Bool)
    (hmoderate : 1 / ((i.1 : ℝ) + 1) ≤ c) :
    midpointRemotePhaseCellSourceIntegral c i ≤
      midpointRemoteModerateScalarMajorant i := by
  have hmass := midpointRemotePhaseCellGaussianMass_le_weightMajorant i
  have hheight := midpointRemotePhaseCellSourceIntegral_le_height_mass hc i
  have hn1 : 0 < (i.1 : ℝ) + 1 := by positivity
  have hinv : 1 / c ≤ (i.1 : ℝ) + 1 := by
    have hmod := (div_le_iff₀ hn1).1 hmoderate
    apply (div_le_iff₀ hc).2
    simpa [mul_comm] using hmod
  have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hcoef : 2 / (Real.pi * c) ≤ 2 * ((i.1 : ℝ) + 1) := by
    have hpic : 0 < Real.pi * c := mul_pos Real.pi_pos hc
    rw [div_le_iff₀ hpic]
    have hcinv : 1 ≤ c * ((i.1 : ℝ) + 1) := by
      have := (div_le_iff₀ hc).1 hinv
      simpa [mul_comm] using this
    nlinarith [mul_le_mul_of_nonneg_right hpi hc.le]
  have hmass0 : 0 ≤
      (standardGaussianMeasure (midpointRemotePhaseCell i)).toReal :=
    ENNReal.toReal_nonneg
  have hweight0 : 0 ≤ midpointRemoteBranchWeightMajorant i := by
    unfold midpointRemoteBranchWeightMajorant
    positivity
  calc
    midpointRemotePhaseCellSourceIntegral c i ≤
        (2 / (Real.pi * c)) *
          (standardGaussianMeasure (midpointRemotePhaseCell i)).toReal := hheight
    _ ≤ (2 * ((i.1 : ℝ) + 1)) * midpointRemoteBranchWeightMajorant i :=
      mul_le_mul hcoef hmass hmass0 (by positivity)
    _ = midpointRemoteModerateScalarMajorant i := by
      unfold midpointRemoteModerateScalarMajorant
      ring

theorem norm_midpointConditionalResponse_le_on_phaseCell
    (i : ℕ × Bool) {z : ℝ × ℝ} (hz : z ∈ midpointRemotePhaseCell i) :
    ‖midpointConditionalResponse z‖ ≤ 26 + 8 * (i.1 : ℝ) := by
  have hupper : radiusSquared z ≤ 6 + 2 * (i.1 : ℝ) := by
    have hord : midpointRemotePhaseOrdinal i ≤ 2 * i.1 + 1 := by
      unfold midpointRemotePhaseOrdinal
      split <;> omega
    have hordReal : (midpointRemotePhaseOrdinal i : ℝ) ≤
        2 * (i.1 : ℝ) + 1 := by exact_mod_cast hord
    nlinarith [hz.2.le]
  have hnormSq := productNormSq_le_radiusSquared z
  have hU0 : 0 ≤ 6 + 2 * (i.1 : ℝ) := by positivity
  have hnormU : ‖z‖ ^ 2 ≤ 6 + 2 * (i.1 : ℝ) := hnormSq.trans hupper
  have hnormSqrt : ‖z‖ ≤ Real.sqrt (6 + 2 * (i.1 : ℝ)) := by
    rw [← sq_le_sq₀ (norm_nonneg z)
      (Real.sqrt_nonneg (6 + 2 * (i.1 : ℝ))), Real.sq_sqrt hU0]
    exact hnormU
  have hsqrtU : Real.sqrt (6 + 2 * (i.1 : ℝ)) ≤
      6 + 2 * (i.1 : ℝ) := by
    have hsqrt0 := Real.sqrt_nonneg (6 + 2 * (i.1 : ℝ))
    have hsqrtSq := Real.sq_sqrt hU0
    have hU1 : 1 ≤ 6 + 2 * (i.1 : ℝ) := by
      have hn : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg i.1
      linarith
    nlinarith
  have hnormR : ‖z‖ ≤ 6 + 2 * (i.1 : ℝ) := hnormSqrt.trans hsqrtU
  have htwist := norm_affineRadialTwist_le_two Real.pi z
  unfold midpointConditionalResponse
  rw [norm_smul, Real.norm_eq_abs]
  norm_num
  calc
    2 * ‖affineRadialTwist Real.pi z - ((1, 0) : ℝ × ℝ)‖ ≤
        2 * (‖affineRadialTwist Real.pi z‖ + ‖((1, 0) : ℝ × ℝ)‖) := by
      gcongr
      exact norm_sub_le _ _
    _ ≤ 2 * (2 * ‖z‖ + 1) := by
      norm_num
      gcongr
    _ ≤ 26 + 8 * (i.1 : ℝ) := by
      have hn : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg i.1
      nlinarith [hnormR]

theorem norm_midpointRemotePhaseCellSourceNumerator_le_response_scalar
    {c : ℝ} (hc : 0 < c) (i : ℕ × Bool) :
    ‖midpointRemotePhaseCellSourceNumerator c i‖ ≤
      (26 + 8 * (i.1 : ℝ)) * midpointRemotePhaseCellSourceIntegral c i := by
  unfold midpointRemotePhaseCellSourceNumerator
    midpointRemotePhaseCellSourceIntegral
  have hscalarInt := integrable_midpointActualSourceKernel hc
  have hg : IntegrableOn
      (fun z => (26 + 8 * (i.1 : ℝ)) * midpointActualSourceKernel c z)
      (midpointRemotePhaseCell i) standardGaussianMeasure :=
    (hscalarInt.const_mul (26 + 8 * (i.1 : ℝ))).integrableOn
  calc
    ‖∫ z in midpointRemotePhaseCell i,
        midpointActualSourceNumeratorIntegrand c z
          ∂standardGaussianMeasure‖ ≤
        ∫ z in midpointRemotePhaseCell i,
          (26 + 8 * (i.1 : ℝ)) * midpointActualSourceKernel c z
            ∂standardGaussianMeasure := by
      apply norm_integral_le_of_norm_le hg
      filter_upwards [ae_restrict_mem
        (measurableSet_midpointRemotePhaseCell i)] with z hz
      unfold midpointActualSourceNumeratorIntegrand
      rw [norm_smul, Real.norm_eq_abs]
      have hk0 : 0 ≤ midpointActualSourceKernel c z := by
        unfold midpointActualSourceKernel
        exact additiveGaussianKernelReal_nonneg
          (ouPosteriorVariance_pos hc (by norm_num)) _ _
      rw [abs_of_nonneg hk0]
      simpa [mul_comm] using mul_le_mul_of_nonneg_left
        (norm_midpointConditionalResponse_le_on_phaseCell i hz) hk0
    _ = (26 + 8 * (i.1 : ℝ)) *
        ∫ z in midpointRemotePhaseCell i, midpointActualSourceKernel c z
          ∂standardGaussianMeasure := by
      rw [MeasureTheory.integral_const_mul]

theorem norm_midpointRemotePhaseCellSourceNumerator_le_moderateMajorant
    {c : ℝ} (hc : 0 < c) (i : ℕ × Bool)
    (hmoderate : 1 / ((i.1 : ℝ) + 1) ≤ c) :
    ‖midpointRemotePhaseCellSourceNumerator c i‖ ≤
      midpointRemoteModerateVectorMajorant i := by
  have hresponse := norm_midpointRemotePhaseCellSourceNumerator_le_response_scalar hc i
  have hscalar := midpointRemotePhaseCellSourceIntegral_le_moderateMajorant
    hc i hmoderate
  have hfactor : 0 ≤ 26 + 8 * (i.1 : ℝ) := by positivity
  exact hresponse.trans (by
    unfold midpointRemoteModerateVectorMajorant
    exact mul_le_mul_of_nonneg_left hscalar hfactor)

theorem summable_midpointRemoteModerateVectorMajorant :
    Summable midpointRemoteModerateVectorMajorant := by
  have hq : ‖Real.exp (-1)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    norm_num
  have hquad :=
    (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 hq).mul_left
      (16 * Real.exp (-2))
  have hlinear :=
    (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hq).mul_left
      (68 * Real.exp (-2))
  have hconstant :=
    (summable_geometric_of_norm_lt_one hq).mul_left
      (52 * Real.exp (-2))
  have hg : Summable (fun n : ℕ =>
      (26 + 8 * (n : ℝ)) * (2 * ((n : ℝ) + 1)) *
        Real.exp (-2) * Real.exp (-1) ^ n) := by
    refine (hconstant.add hlinear |>.add hquad).congr ?_
    intro n
    simp only [pow_one, pow_two]
    ring
  refine (summable_prod_of_nonneg
    (f := midpointRemoteModerateVectorMajorant) (by
      intro i
      unfold midpointRemoteModerateVectorMajorant
        midpointRemoteModerateScalarMajorant
      exact mul_nonneg (by positivity)
        (mul_nonneg (by positivity) (by
          unfold midpointRemoteBranchWeightMajorant
          positivity)))).2 ⟨?_, ?_⟩
  · intro n
    exact summable_of_hasFiniteSupport (Set.toFinite _)
  · have hg2 : Summable (fun n : ℕ =>
        2 * ((26 + 8 * (n : ℝ)) *
          (2 * ((n : ℝ) + 1) *
            (Real.exp (-2) * Real.exp (-1) ^ n)))) := by
      refine (hg.mul_left 2).congr ?_
      intro n
      ring
    simpa [midpointRemoteModerateVectorMajorant,
      midpointRemoteModerateScalarMajorant,
      midpointRemoteBranchWeightMajorant] using hg2

theorem midpointRemoteModerateScalarMajorant_le_vectorMajorant
    (i : ℕ × Bool) :
    midpointRemoteModerateScalarMajorant i ≤
      midpointRemoteModerateVectorMajorant i := by
  unfold midpointRemoteModerateVectorMajorant
  have hscalar : 0 ≤ midpointRemoteModerateScalarMajorant i := by
    unfold midpointRemoteModerateScalarMajorant
      midpointRemoteBranchWeightMajorant
    positivity
  have hfactor : 1 ≤ 26 + 8 * (i.1 : ℝ) := by
    have hn : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg i.1
    linarith
  nlinarith

/-- Exact two-regime reduction.  The moderate regime is proved above.  Thus
the only remaining geometric input is a bound in the genuinely local regime
`c < 1/(n+1)`, where output coercivity and Jacobian cancellation must be kept.
Once supplied, the actual scalar/vector phase series satisfy Tannery with the
proved quadratic-geometric majorant. -/
theorem midpointRemotePhaseCellScalarVector_tsum_tendsto_of_smallNoiseBound
    (hsmall : ∀ᶠ c : ℝ in 𝓝[>] (0 : ℝ), ∀ i : ℕ × Bool,
      c < 1 / ((i.1 : ℝ) + 1) →
        ‖midpointRemotePhaseCellSourceIntegral c i‖ ≤
            midpointRemoteModerateVectorMajorant i ∧
          ‖midpointRemotePhaseCellSourceNumerator c i‖ ≤
            midpointRemoteModerateVectorMajorant i) :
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
  apply midpointRemotePhaseCellScalarVector_tsum_tendsto
    midpointRemoteModerateVectorMajorant
    summable_midpointRemoteModerateVectorMajorant
    midpointRemotePhaseCellSourceIntegral_tendsto
    midpointRemotePhaseCellSourceNumerator_tendsto
  filter_upwards [hsmall, self_mem_nhdsWithin] with c hcSmall hc i
  by_cases hregime : c < 1 / ((i.1 : ℝ) + 1)
  · exact hcSmall i hregime
  · have hmoderate : 1 / ((i.1 : ℝ) + 1) ≤ c := le_of_not_gt hregime
    have hscalar := midpointRemotePhaseCellSourceIntegral_le_moderateMajorant
      hc i hmoderate
    have hscalar0 : 0 ≤ midpointRemotePhaseCellSourceIntegral c i := by
      unfold midpointRemotePhaseCellSourceIntegral
      exact integral_nonneg_of_ae (Filter.Eventually.of_forall fun z => by
        unfold midpointActualSourceKernel
        exact additiveGaussianKernelReal_nonneg
          (ouPosteriorVariance_pos hc (by norm_num)) _ _)
    constructor
    · rw [Real.norm_eq_abs, abs_of_nonneg hscalar0]
      exact hscalar.trans
        (midpointRemoteModerateScalarMajorant_le_vectorMajorant i)
    · exact norm_midpointRemotePhaseCellSourceNumerator_le_moderateMajorant
        hc i hmoderate

/-! ## A matching diagonal obstruction for the unproved local regime -/

/-- A unit contribution at phase `n` and noise step `n+1`.  It lies strictly
below the inverse-phase threshold: the proved moderate estimate never sees
it. -/
def inversePhaseSmallNoiseSpike (k n : ℕ) : ℝ :=
  if k = n + 1 then 1 else 0

theorem inversePhaseSmallNoiseSpike_eq_zero_of_moderate
    {k n : ℕ} (hkn : k ≤ n) :
    inversePhaseSmallNoiseSpike k n = 0 := by
  unfold inversePhaseSmallNoiseSpike
  split_ifs with h
  · omega
  · rfl

theorem inversePhaseSmallNoiseSpike_pointwise_tendsto_zero (n : ℕ) :
    Tendsto (fun k : ℕ => inversePhaseSmallNoiseSpike k n)
      atTop (𝓝 (0 : ℝ)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_atTop.2 ⟨n + 2, fun k hk => hk⟩] with k hk
  unfold inversePhaseSmallNoiseSpike
  have hne : k ≠ n + 1 := by omega
  simp [hne]

theorem tsum_inversePhaseSmallNoiseSpike_succ (k : ℕ) :
    ∑' n : ℕ, inversePhaseSmallNoiseSpike (k + 1) n = 1 := by
  unfold inversePhaseSmallNoiseSpike
  have heq : (fun n : ℕ => if k + 1 = n + 1 then (1 : ℝ) else 0) =
      fun n : ℕ => if k = n then (1 : ℝ) else 0 := by
    funext n
    simp only [Nat.add_right_cancel_iff]
  rw [heq]
  exact tsum_ite_eq' k (fun _n : ℕ => (1 : ℝ))

/-- Pointwise convergence plus the complete moderate-noise majorant still
does not control mass travelling diagonally through the small-noise regime.
This is the precise obstruction that the missing quantitative local
Jacobian theorem must remove. -/
theorem inversePhaseSmallNoiseSpike_tsum_not_tendsto_zero :
    ¬ Tendsto (fun k : ℕ => ∑' n : ℕ, inversePhaseSmallNoiseSpike k n)
      atTop (𝓝 (0 : ℝ)) := by
  intro hzero
  have hone : Tendsto
      (fun k : ℕ => ∑' n : ℕ, inversePhaseSmallNoiseSpike (k + 1) n)
      atTop (𝓝 (1 : ℝ)) := by
    simpa only [tsum_inversePhaseSmallNoiseSpike_succ] using tendsto_const_nhds
  have hshift : Tendsto
      (fun k : ℕ => ∑' n : ℕ, inversePhaseSmallNoiseSpike (k + 1) n)
      atTop (𝓝 (0 : ℝ)) := by
    exact hzero.comp (tendsto_add_atTop_nat 1)
  have : (1 : ℝ) = 0 := tendsto_nhds_unique hone hshift
  norm_num at this

/-- The phasewise limit and the complete moderate-noise estimate cannot, by
themselves, yield the simultaneous small-noise majorant needed by Tannery.

Indeed, the diagonal spike is zero in every moderate pair `k ≤ n` and tends
to zero for every fixed phase `n`, but any phase-only envelope that bounds it
for every positive-noise step must dominate `1` at every phase.  Such an
envelope cannot be summable.  Thus the missing local Jacobian/output-gap
estimate in `midpointRemotePhaseCellScalarVector_tsum_tendsto_of_smallNoiseBound`
is a genuinely additional geometric statement: it cannot be reconstructed
from the already proved phasewise convergence and moderate regime.
-/
theorem inversePhaseSmallNoiseSpike_no_summable_simultaneous_majorant :
    ¬ ∃ majorant : ℕ → ℝ, Summable majorant ∧
      ∀ k n : ℕ, ‖inversePhaseSmallNoiseSpike k n‖ ≤ majorant n := by
  rintro ⟨majorant, hsummable, hmajorant⟩
  have htoZero : Tendsto majorant atTop (𝓝 (0 : ℝ)) :=
    hsummable.tendsto_atTop_zero
  have hsmall : ∀ᶠ n : ℕ in atTop, majorant n < (1 / 2 : ℝ) := by
    exact htoZero.eventually
      (show ∀ᶠ x : ℝ in 𝓝 (0 : ℝ), x < (1 / 2 : ℝ) from
        Iio_mem_nhds (by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsmall
  have hbound := hmajorant (N + 1) N
  have hone : ‖inversePhaseSmallNoiseSpike (N + 1) N‖ = (1 : ℝ) := by
    simp [inversePhaseSmallNoiseSpike]
  rw [hone] at hbound
  have hstrict := hN N le_rfl
  linarith

/-- A compact certificate of the exact logical gap in the countable regular
cell argument.  It packages the three properties that the current
phasewise-plus-moderate proof route supplies, while the final conjunct
formally denies its required Tannery hypothesis. -/
theorem phasewise_and_moderate_control_do_not_imply_tannery :
    (∀ n : ℕ, Tendsto (fun k : ℕ => inversePhaseSmallNoiseSpike k n)
      atTop (𝓝 (0 : ℝ))) ∧
    (∀ {k n : ℕ}, k ≤ n → inversePhaseSmallNoiseSpike k n = 0) ∧
    ¬ ∃ majorant : ℕ → ℝ, Summable majorant ∧
      ∀ k n : ℕ, ‖inversePhaseSmallNoiseSpike k n‖ ≤ majorant n := by
  refine ⟨inversePhaseSmallNoiseSpike_pointwise_tendsto_zero, ?_,
    inversePhaseSmallNoiseSpike_no_summable_simultaneous_majorant⟩
  intro k n hkn
  exact inversePhaseSmallNoiseSpike_eq_zero_of_moderate hkn

end

end VPSP.RadialTwistMidpointRegularPhaseSafeNeighborhood

#print axioms VPSP.RadialTwistMidpointRegularPhaseSafeNeighborhood.midpointRemoteClosedPhaseCell_fiber_unique
#print axioms VPSP.RadialTwistMidpointRegularPhaseSafeNeighborhood.midpointRemotePhaseSafeSource_subset_cell_chart
#print axioms VPSP.RadialTwistMidpointRegularPhaseSafeNeighborhood.midpointRemotePhaseCellScalarRemainder_tendsto_zero
#print axioms VPSP.RadialTwistMidpointRegularPhaseSafeNeighborhood.midpointRemotePhaseCellVectorRemainder_tendsto_zero
#print axioms VPSP.RadialTwistMidpointRegularPhaseSafeNeighborhood.midpointRemotePhaseCellSourceIntegral_tendsto
#print axioms VPSP.RadialTwistMidpointRegularPhaseSafeNeighborhood.midpointRemotePhaseCellSourceNumerator_tendsto
#print axioms VPSP.RadialTwistMidpointRegularPhaseSafeNeighborhood.no_uniform_positive_refresh_kernel_height
#print axioms VPSP.RadialTwistMidpointRegularPhaseSafeNeighborhood.hasDerivAt_midpointRadialEnergy
#print axioms VPSP.RadialTwistMidpointRegularPhaseSafeNeighborhood.two_lt_abs_midpoint_jacobian_of_energy_band
#print axioms VPSP.RadialTwistMidpointRegularPhaseSafeNeighborhood.deriv_midpointRadialEnergy_lt_neg_two_on_descending_energy_band
#print axioms VPSP.RadialTwistMidpointRegularPhaseSafeNeighborhood.midpointRadialEnergy_descending_energyBand_unique
#print axioms VPSP.RadialTwistMidpointRegularPhaseSafeNeighborhood.straightInterpolation_injOn_midpointPhaseCellTargetEnergyBand
#print axioms VPSP.RadialTwistMidpointRegularPhaseSafeNeighborhood.integral_image_midpointPhaseCellTargetEnergyBand
#print axioms VPSP.RadialTwistMidpointRegularPhaseSafeNeighborhood.midpointRemotePhaseCellSourceIntegral_le_moderateMajorant
#print axioms VPSP.RadialTwistMidpointRegularPhaseSafeNeighborhood.norm_midpointRemotePhaseCellSourceNumerator_le_moderateMajorant
#print axioms VPSP.RadialTwistMidpointRegularPhaseSafeNeighborhood.summable_midpointRemoteModerateVectorMajorant
#print axioms VPSP.RadialTwistMidpointRegularPhaseSafeNeighborhood.midpointRemotePhaseCellScalarVector_tsum_tendsto_of_smallNoiseBound
#print axioms VPSP.RadialTwistMidpointRegularPhaseSafeNeighborhood.inversePhaseSmallNoiseSpike_tsum_not_tendsto_zero
#print axioms VPSP.RadialTwistMidpointRegularPhaseSafeNeighborhood.inversePhaseSmallNoiseSpike_no_summable_simultaneous_majorant
#print axioms VPSP.RadialTwistMidpointRegularPhaseSafeNeighborhood.phasewise_and_moderate_control_do_not_imply_tannery
