import Research.NoiseSelectedRectification.RadialTwistMidpointOneCircleAngularLift
import Research.NoiseSelectedRectification.RadialTwistCausticRadiusSummability
import Research.NoiseSelectedRectification.RadialTwistCausticTubeDisjointness
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Summable prelimit envelope for the midpoint caustic-circle series

This file upgrades the single-circle normal majorant to a bound summable over
all physical integer phases.  The source Gaussian decay is retained as
`exp (-R/8)`; this is deliberately weaker than the limiting coefficient's
`exp (-R/2)`, but it is strong enough for Tannery.

The theorem controls the sum of separately defined physical tube
contributions.  Identifying that sum with the full posterior denominator
still requires a measurable disjoint tube decomposition and a negligible
tube-complement/noncaustic theorem.
-/

namespace VPSP.RadialTwistMidpointCircleSeriesTannery

open Filter Topology Set MeasureTheory
open VPSP.RadialTwistMidpointPosteriorVelocity
open VPSP.RadialTwistCausticRadiusSummability
open VPSP.RadialTwistMidpointOneCircleGaussianScaling
open VPSP.RadialTwistMidpointOneCircleFullNormal
open VPSP.RadialTwistMidpointOneCirclePrelimitTail
open VPSP.RadialTwistMidpointOneCircleAngularLift

noncomputable section

/-- Full-angle prelimit envelope attached to a physical integer phase.  The
radius-zero and nonphysical phases are set to zero rather than divided by. -/
def physicalCircleFullPhaseMajorant (κ : ℝ) (n : ℤ) : ℝ :=
  let R := integerCausticRadiusSq κ n
  if 0 < R then oneCircleFullPhaseMajorant κ (Real.sqrt R) else 0

theorem summable_exp_neg_positiveCausticRadiusSq_eighth
    {κ : ℝ} (hκ : 0 < κ) :
    Summable (fun n : ℕ =>
      Real.exp (-(positiveCausticRadiusSq κ n) / 8)) := by
  have hc : -Real.pi / (4 * κ) < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) (by positivity)
  have hs : Summable
      (fun n : ℕ => Real.exp ((n : ℝ) * (-Real.pi / (4 * κ)))) :=
    Real.summable_exp_nat_mul_iff.mpr hc
  have hscaled := hs.mul_left
    (Real.exp (-((1 : ℝ) / 2) - Real.pi / (8 * κ)))
  refine hscaled.congr ?_
  intro n
  rw [← Real.exp_add]
  congr 1
  unfold positiveCausticRadiusSq
  field_simp [ne_of_gt hκ]
  ring

theorem physicalCircleFullPhaseMajorant_ofNat
    {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    physicalCircleFullPhaseMajorant κ (n : ℤ) =
      oneCircleFullPhaseMajorant κ
        (Real.sqrt (positiveCausticRadiusSq κ n)) := by
  have hR : 0 < positiveCausticRadiusSq κ n := by
    linarith [positiveCausticRadiusSq_ge_four hκ n]
  simp [physicalCircleFullPhaseMajorant,
    integerCausticRadiusSq_ofNat, hR]

theorem summable_physicalCircleFullPhaseMajorant_ofNat
    {κ : ℝ} (hκ : 0 < κ) :
    Summable (fun n : ℕ =>
      physicalCircleFullPhaseMajorant κ (n : ℤ)) := by
  let C := (2 * Real.pi) *
    ((2 / Real.pi) * (2 * Real.pi)⁻¹ *
      ((3 / 2 : ℝ) * (24 + 2 * Real.sqrt (2 * Real.pi))) / |κ|)
  have hbase := summable_exp_neg_positiveCausticRadiusSq_eighth hκ
  have hscaled := hbase.mul_left C
  refine hscaled.congr ?_
  intro n
  rw [physicalCircleFullPhaseMajorant_ofNat hκ]
  unfold oneCircleFullPhaseMajorant oneCircleNormalPhaseMajorant C
  have hR : 0 ≤ positiveCausticRadiusSq κ n := by
    linarith [positiveCausticRadiusSq_ge_four hκ n]
  rw [Real.sq_sqrt hR]
  ring

theorem summable_physicalCircleFullPhaseMajorant_neg
    {κ : ℝ} (hκ : 0 < κ) :
    Summable (fun n : ℕ =>
      physicalCircleFullPhaseMajorant κ (-(n : ℤ))) := by
  obtain ⟨N, hN⟩ := exists_negativePhase_nonphysical_cutoff hκ
  apply summable_of_hasFiniteSupport
  refine (Set.finite_Iic N).subset ?_
  intro n hnSupport
  by_contra hnle
  have hNlt : N < n := Nat.lt_of_not_ge hnle
  have hcast : (N : ℤ) < (n : ℤ) := by exact_mod_cast hNlt
  have hInt : -(n : ℤ) < -(N : ℤ) := by omega
  have hRneg := hN (-(n : ℤ)) hInt
  have hzero : physicalCircleFullPhaseMajorant κ (-(n : ℤ)) = 0 := by
    simp [physicalCircleFullPhaseMajorant, not_lt_of_ge hRneg.le]
  exact hnSupport hzero

/-- The actual radius-dependent full-angle envelope is summable over every
physical integer phase.  This is the non-generic analytic hypothesis needed
by a later Tannery application. -/
theorem summable_physicalCircleFullPhaseMajorant
    {κ : ℝ} (hκ : 0 < κ) :
    Summable (physicalCircleFullPhaseMajorant κ) := by
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨summable_physicalCircleFullPhaseMajorant_ofNat hκ,
    summable_physicalCircleFullPhaseMajorant_neg hκ⟩

/-- A full-angle tube contribution inherits the explicit radius-only phase
bound from any certified normal majorant. -/
theorem norm_fullAngularPhysicalTubeContribution_le_of_majorant
    {κ r δ ε : ℝ} (hκ : κ ≠ 0) (hr : 0 < r) (hr2 : 2 ≤ r)
    (hδ0 : 0 ≤ δ) (hδHalf : δ ≤ r / 2)
    (hε : ε ∈ Ioc (0 : ℝ) 1)
    (hmajorantIntegrable :
      Integrable (oneCirclePrelimitMajorant κ r δ) volume)
    (hmajorant : ∀ φ u : ℝ, |ε * u| ≤ δ →
      ‖rescaledOneCircleLikelihoodIntegrand κ r ε (φ, u)‖ ≤
        oneCirclePrelimitMajorant κ r δ u) :
    ‖fullAngularPhysicalTubeContribution κ r δ ε‖ ≤
      oneCircleFullPhaseMajorant κ r := by
  have hnormal : ‖physicalTubeNormalContribution κ r δ 0 ε‖ ≤
      ∫ u : ℝ, oneCirclePrelimitMajorant κ r δ u ∂volume := by
    apply norm_integral_le_of_norm_le hmajorantIntegrable
    exact Filter.Eventually.of_forall fun u => by
      by_cases hu : u ∈ physicalRescaledNormalSet δ ε
      · rw [physicalTubeNormalIntegrand, Set.indicator_of_mem hu]
        exact hmajorant 0 u hu
      · rw [physicalTubeNormalIntegrand, Set.indicator_of_notMem hu, norm_zero]
        unfold oneCirclePrelimitMajorant
        exact mul_nonneg (by positivity)
          (oneCirclePrelimitNormalEnvelope_nonneg κ r δ u)
  have hintegral := integral_oneCirclePrelimitMajorant_le
    hκ hr hr2 hδ0 hδHalf
  rw [fullAngularPhysicalTubeContribution_eq (ne_of_gt hε.1)]
  calc
    ‖(2 * Real.pi) * physicalTubeNormalContribution κ r δ 0 ε‖ =
        (2 * Real.pi) *
          ‖physicalTubeNormalContribution κ r δ 0 ε‖ := by
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      simp [Real.norm_eq_abs]
    _ ≤ (2 * Real.pi) *
          (∫ u : ℝ, oneCirclePrelimitMajorant κ r δ u ∂volume) := by
      gcongr
    _ ≤ (2 * Real.pi) * oneCircleNormalPhaseMajorant κ r := by
      gcongr
    _ = oneCircleFullPhaseMajorant κ r := rfl

private theorem positiveCircleRadius_pos
    {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    0 < Real.sqrt (positiveCausticRadiusSq κ n) := by
  apply Real.sqrt_pos.2
  linarith [positiveCausticRadiusSq_ge_four hκ n]

private theorem positiveCircleRadius_sq_mem
    {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    Real.sqrt (positiveCausticRadiusSq κ n) ^ 2 ∈
      midpointCausticRadiusSqSet κ := by
  have hR : 0 ≤ positiveCausticRadiusSq κ n := by
    linarith [positiveCausticRadiusSq_ge_four hκ n]
  simpa [Real.sq_sqrt hR] using positiveCausticRadiusSq_mem hκ n

/-- A concrete, proof-selected tube width for every circle in the positive
phase tail.  Its specification includes the actual likelihood majorant, not
only geometric disjointness. -/
def positiveCircleTubeWidth (κ : ℝ) (hκ : 0 < κ) (n : ℕ) : ℝ :=
  Classical.choose (exists_integrable_prelimit_normal_majorant
    (ne_of_gt hκ) (positiveCircleRadius_pos hκ n)
      (positiveCircleRadius_sq_mem hκ n))

theorem positiveCircleTubeWidth_spec
    {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    0 < positiveCircleTubeWidth κ hκ n ∧
    positiveCircleTubeWidth κ hκ n ≤
      Real.sqrt (positiveCausticRadiusSq κ n) / 2 ∧
    positiveCircleTubeWidth κ hκ n ≤
      Real.pi / (4 * |κ| * Real.sqrt (positiveCausticRadiusSq κ n)) ∧
    Integrable
      (oneCirclePrelimitMajorant κ
        (Real.sqrt (positiveCausticRadiusSq κ n))
        (positiveCircleTubeWidth κ hκ n)) volume ∧
    ∀ {ε : ℝ}, ε ∈ Ioc (0 : ℝ) 1 →
      ∀ φ u : ℝ, |ε * u| ≤ positiveCircleTubeWidth κ hκ n →
        ‖rescaledOneCircleLikelihoodIntegrand κ
          (Real.sqrt (positiveCausticRadiusSq κ n)) ε (φ, u)‖ ≤
          oneCirclePrelimitMajorant κ
            (Real.sqrt (positiveCausticRadiusSq κ n))
            (positiveCircleTubeWidth κ hκ n) u := by
  exact Classical.choose_spec (exists_integrable_prelimit_normal_majorant
    (ne_of_gt hκ) (positiveCircleRadius_pos hκ n)
      (positiveCircleRadius_sq_mem hκ n))

def positiveCirclePhysicalTubeContribution
    (κ : ℝ) (hκ : 0 < κ) (n : ℕ) (ε : ℝ) : ℝ :=
  fullAngularPhysicalTubeContribution κ
    (Real.sqrt (positiveCausticRadiusSq κ n))
    (positiveCircleTubeWidth κ hκ n) ε

theorem positiveCirclePhysicalTubeContribution_tendsto
    {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    Tendsto (positiveCirclePhysicalTubeContribution κ hκ n)
      (𝓝[>] 0)
      (𝓝 (oneCircleFullTubeCoefficient κ
        (Real.sqrt (positiveCausticRadiusSq κ n)))) := by
  rcases positiveCircleTubeWidth_spec hκ n with
    ⟨hδ, _hδHalf, _hδLattice, hmajorantIntegrable, hmajorant⟩
  have hnormal := physicalTubeNormalContribution_tendsto_of_majorant
    (positiveCircleRadius_pos hκ n) hδ
    (positiveCircleRadius_sq_mem hκ n) hmajorantIntegrable hmajorant
  have hscaled := (tendsto_const_nhds : Tendsto
      (fun _ : ℝ => 2 * Real.pi) (𝓝[>] 0) (𝓝 (2 * Real.pi))).mul
        (hnormal 0)
  change Tendsto (positiveCirclePhysicalTubeContribution κ hκ n)
    (𝓝[>] 0) (𝓝 ((2 * Real.pi) *
      oneCircleFullNormalCoefficient κ
        (Real.sqrt (positiveCausticRadiusSq κ n))))
  apply hscaled.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (fullAngularPhysicalTubeContribution_eq (ne_of_gt hε) κ
    (Real.sqrt (positiveCausticRadiusSq κ n))
      (positiveCircleTubeWidth κ hκ n)).symm

/-- The selected actual full-angle tube contribution is uniformly bounded by
the already proved summable radius-only phase envelope. -/
theorem norm_positiveCirclePhysicalTubeContribution_le
    {κ : ℝ} (hκ : 0 < κ) (n : ℕ)
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) :
    ‖positiveCirclePhysicalTubeContribution κ hκ n ε‖ ≤
      physicalCircleFullPhaseMajorant κ (n : ℤ) := by
  rcases positiveCircleTubeWidth_spec hκ n with
    ⟨hδ, hδHalf, _hδLattice, hmajorantIntegrable, hmajorant⟩
  have hr2 : 2 ≤ Real.sqrt (positiveCausticRadiusSq κ n) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [positiveCausticRadiusSq_ge_four hκ n]
  have hbound := norm_fullAngularPhysicalTubeContribution_le_of_majorant
    (ne_of_gt hκ) (positiveCircleRadius_pos hκ n) hr2 hδ.le hδHalf hε
      hmajorantIntegrable (fun φ u hu => hmajorant hε φ u hu)
  rw [positiveCirclePhysicalTubeContribution,
    physicalCircleFullPhaseMajorant_ofNat hκ]
  exact hbound

/-- Tannery for the genuinely infinite positive-phase circle tail, using the
actual tube contributions and the explicit summable `exp(-R/8)` envelope.
The finite negative physical prefix can be added by finite-sum continuity;
the remaining substantive gate is identifying the tube sum with the full
posterior integral by controlling its complement. -/
theorem positiveCirclePhysicalTubeSeries_tendsto
    {κ : ℝ} (hκ : 0 < κ) :
    Tendsto
      (fun ε : ℝ => ∑' n : ℕ,
        positiveCirclePhysicalTubeContribution κ hκ n ε)
      (𝓝[>] 0)
      (𝓝 (∑' n : ℕ, oneCircleFullTubeCoefficient κ
        (Real.sqrt (positiveCausticRadiusSq κ n)))) := by
  have hbound : Summable (fun n : ℕ =>
      physicalCircleFullPhaseMajorant κ (n : ℤ)) :=
    summable_physicalCircleFullPhaseMajorant_ofNat hκ
  have hbranch : ∀ n : ℕ,
      Tendsto (positiveCirclePhysicalTubeContribution κ hκ n)
        (𝓝[>] 0)
        (𝓝 (oneCircleFullTubeCoefficient κ
          (Real.sqrt (positiveCausticRadiusSq κ n)))) :=
    positiveCirclePhysicalTubeContribution_tendsto hκ
  have hdom : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ n : ℕ,
      ‖positiveCirclePhysicalTubeContribution κ hκ n ε‖ ≤
        physicalCircleFullPhaseMajorant κ (n : ℤ) := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    exact fun n => norm_positiveCirclePhysicalTubeContribution_le hκ n hε
  exact tendsto_tsum_of_dominated_convergence hbound hbranch hdom

private theorem physicalIntegerCircleRadius_pos
    {κ : ℝ} (n : ℤ)
    (hR : 0 < integerCausticRadiusSq κ n) :
    0 < Real.sqrt (integerCausticRadiusSq κ n) :=
  Real.sqrt_pos.2 hR

private theorem physicalIntegerCircleRadius_sq_mem
    {κ : ℝ} (hκ : 0 < κ) (n : ℤ)
    (hR : 0 < integerCausticRadiusSq κ n) :
    Real.sqrt (integerCausticRadiusSq κ n) ^ 2 ∈
      midpointCausticRadiusSqSet κ := by
  have hmem : integerCausticRadiusSq κ n ∈
      midpointCausticRadiusSqSet κ :=
    (mem_midpointCausticRadiusSqSet_iff (ne_of_gt hκ)).2
      ⟨hR.le, n, rfl⟩
  simpa [Real.sq_sqrt hR.le] using hmem

/-- A proof-selected tube width for an arbitrary physical integer phase.
Unlike the positive-tail selector above, this definition is total: a
nonphysical or radius-zero phase receives width zero. -/
def physicalIntegerCircleTubeWidth
    (κ : ℝ) (hκ : 0 < κ) (n : ℤ) : ℝ :=
  if hR : 0 < integerCausticRadiusSq κ n then
    Classical.choose (exists_integrable_prelimit_normal_majorant
      (ne_of_gt hκ) (physicalIntegerCircleRadius_pos n hR)
        (physicalIntegerCircleRadius_sq_mem hκ n hR))
  else 0

theorem physicalIntegerCircleTubeWidth_spec
    {κ : ℝ} (hκ : 0 < κ) (n : ℤ)
    (hR : 0 < integerCausticRadiusSq κ n) :
    0 < physicalIntegerCircleTubeWidth κ hκ n ∧
    physicalIntegerCircleTubeWidth κ hκ n ≤
      Real.sqrt (integerCausticRadiusSq κ n) / 2 ∧
    physicalIntegerCircleTubeWidth κ hκ n ≤
      Real.pi /
        (4 * |κ| * Real.sqrt (integerCausticRadiusSq κ n)) ∧
    Integrable
      (oneCirclePrelimitMajorant κ
        (Real.sqrt (integerCausticRadiusSq κ n))
        (physicalIntegerCircleTubeWidth κ hκ n)) volume ∧
    ∀ {ε : ℝ}, ε ∈ Ioc (0 : ℝ) 1 →
      ∀ φ u : ℝ, |ε * u| ≤ physicalIntegerCircleTubeWidth κ hκ n →
        ‖rescaledOneCircleLikelihoodIntegrand κ
          (Real.sqrt (integerCausticRadiusSq κ n)) ε (φ, u)‖ ≤
          oneCirclePrelimitMajorant κ
            (Real.sqrt (integerCausticRadiusSq κ n))
            (physicalIntegerCircleTubeWidth κ hκ n) u := by
  unfold physicalIntegerCircleTubeWidth
  rw [dif_pos hR]
  exact Classical.choose_spec (exists_integrable_prelimit_normal_majorant
    (ne_of_gt hκ) (physicalIntegerCircleRadius_pos n hR)
      (physicalIntegerCircleRadius_sq_mem hκ n hR))

/-- Actual full-angle tube contribution for an arbitrary integer phase.  The
strict physical-radius guard excludes both nonphysical phases and the
degenerate radius-zero phase. -/
def physicalIntegerCircleTubeContribution
    (κ : ℝ) (hκ : 0 < κ) (n : ℤ) (ε : ℝ) : ℝ :=
  if 0 < integerCausticRadiusSq κ n then
    fullAngularPhysicalTubeContribution κ
      (Real.sqrt (integerCausticRadiusSq κ n))
      (physicalIntegerCircleTubeWidth κ hκ n) ε
  else 0

theorem physicalIntegerCircleTubeContribution_tendsto
    {κ : ℝ} (hκ : 0 < κ) (n : ℤ)
    (hR : 0 < integerCausticRadiusSq κ n) :
    Tendsto (physicalIntegerCircleTubeContribution κ hκ n)
      (𝓝[>] 0)
      (𝓝 (oneCircleFullTubeCoefficient κ
        (Real.sqrt (integerCausticRadiusSq κ n)))) := by
  rcases physicalIntegerCircleTubeWidth_spec hκ n hR with
    ⟨hδ, _hδHalf, _hδLattice, hmajorantIntegrable, hmajorant⟩
  have hnormal := physicalTubeNormalContribution_tendsto_of_majorant
    (physicalIntegerCircleRadius_pos n hR) hδ
    (physicalIntegerCircleRadius_sq_mem hκ n hR)
    hmajorantIntegrable hmajorant
  have hscaled := (tendsto_const_nhds : Tendsto
      (fun _ : ℝ => 2 * Real.pi) (𝓝[>] 0) (𝓝 (2 * Real.pi))).mul
        (hnormal 0)
  change Tendsto (physicalIntegerCircleTubeContribution κ hκ n)
    (𝓝[>] 0) (𝓝 ((2 * Real.pi) *
      oneCircleFullNormalCoefficient κ
        (Real.sqrt (integerCausticRadiusSq κ n))))
  apply hscaled.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [physicalIntegerCircleTubeContribution, if_pos hR]
  exact (fullAngularPhysicalTubeContribution_eq (ne_of_gt hε) κ
    (Real.sqrt (integerCausticRadiusSq κ n))
      (physicalIntegerCircleTubeWidth κ hκ n)).symm

private theorem finite_negative_strict_physical_phase_set
    {κ : ℝ} (hκ : 0 < κ) :
    ({n : ℤ | n < 0 ∧ 0 < integerCausticRadiusSq κ n} : Set ℤ).Finite :=
  (finite_negative_physical_phase_set hκ).subset fun _ hn =>
    ⟨hn.1, hn.2.le⟩

/-- The finite set of strictly negative integer phases with positive physical
squared radius.  Keeping the strict inequality prevents a radius-zero phase
from entering a normal-coordinate theorem that divides by the radius. -/
def negativePhysicalPhaseFinset
    (κ : ℝ) (hκ : 0 < κ) : Finset ℤ :=
  (finite_negative_strict_physical_phase_set hκ).toFinset

theorem mem_negativePhysicalPhaseFinset_iff
    {κ : ℝ} (hκ : 0 < κ) (n : ℤ) :
    n ∈ negativePhysicalPhaseFinset κ hκ ↔
      n < 0 ∧ 0 < integerCausticRadiusSq κ n := by
  exact Set.Finite.mem_toFinset _

/-- The actual prelimit contribution of the finite negative physical prefix. -/
def negativePhysicalTubeTotal
    (κ : ℝ) (hκ : 0 < κ) (ε : ℝ) : ℝ :=
  ∑ n ∈ negativePhysicalPhaseFinset κ hκ,
    physicalIntegerCircleTubeContribution κ hκ n ε

/-- The corresponding finite sum of exact one-circle limiting coefficients. -/
def negativePhysicalTubeLimitTotal
    (κ : ℝ) (hκ : 0 < κ) : ℝ :=
  ∑ n ∈ negativePhysicalPhaseFinset κ hκ,
    oneCircleFullTubeCoefficient κ
      (Real.sqrt (integerCausticRadiusSq κ n))

theorem negativePhysicalTubeTotal_tendsto
    {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (negativePhysicalTubeTotal κ hκ)
      (𝓝[>] 0) (𝓝 (negativePhysicalTubeLimitTotal κ hκ)) := by
  unfold negativePhysicalTubeTotal negativePhysicalTubeLimitTotal
  apply tendsto_finsetSum
  intro n hn
  exact physicalIntegerCircleTubeContribution_tendsto hκ n
    ((mem_negativePhysicalPhaseFinset_iff hκ n).mp hn).2

/-- The selected tube series over every strictly physical integer phase:
the negative phases form a finite prefix and the nonnegative phases form the
summable positive tail.  This is deliberately a tube-series object, not a
synonym for the full posterior integral. -/
def fullPhysicalIntegerPhaseTubeSeries
    (κ : ℝ) (hκ : 0 < κ) (ε : ℝ) : ℝ :=
  negativePhysicalTubeTotal κ hκ ε +
    ∑' n : ℕ, positiveCirclePhysicalTubeContribution κ hκ n ε

/-- Exact coefficient series corresponding to
`fullPhysicalIntegerPhaseTubeSeries`. -/
def fullPhysicalIntegerPhaseTubeLimit
    (κ : ℝ) (hκ : 0 < κ) : ℝ :=
  negativePhysicalTubeLimitTotal κ hκ +
    ∑' n : ℕ, oneCircleFullTubeCoefficient κ
      (Real.sqrt (positiveCausticRadiusSq κ n))

/-- Full physical integer-phase tube-series limit.  This closes the finite
negative prefix and infinite positive-tail assembly.  It does **not** identify
the series with the full posterior denominator: that later statement still
needs a measurable disjoint tube decomposition and a vanishing/noncaustic
tube-complement theorem. -/
theorem fullPhysicalIntegerPhaseTubeSeries_tendsto
    {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fullPhysicalIntegerPhaseTubeSeries κ hκ)
      (𝓝[>] 0) (𝓝 (fullPhysicalIntegerPhaseTubeLimit κ hκ)) := by
  exact (negativePhysicalTubeTotal_tendsto hκ).add
    (positiveCirclePhysicalTubeSeries_tendsto hκ)

end

end VPSP.RadialTwistMidpointCircleSeriesTannery

#print axioms VPSP.RadialTwistMidpointCircleSeriesTannery.summable_exp_neg_positiveCausticRadiusSq_eighth
#print axioms VPSP.RadialTwistMidpointCircleSeriesTannery.summable_physicalCircleFullPhaseMajorant
#print axioms VPSP.RadialTwistMidpointCircleSeriesTannery.positiveCirclePhysicalTubeSeries_tendsto
#print axioms VPSP.RadialTwistMidpointCircleSeriesTannery.fullPhysicalIntegerPhaseTubeSeries_tendsto
