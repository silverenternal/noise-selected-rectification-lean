import Research.NoiseSelectedRectification.RadialTwistMidpointCircleSeriesTannery
import Research.NoiseSelectedRectification.RadialTwistPosteriorDenominatorSpatialModulus

/-!
# Measurable disjoint decomposition of the midpoint caustic tubes

The one-circle majorant selector is now constrained by a radius-dependent
lattice-safe width.  This file turns those selected widths into actual source
annuli, proves that the annuli are measurable and pairwise disjoint, and
identifies their countable sum with the set integral over their union.

The complement is retained as an explicit set difference and an exact second
integral.  No assertion that this complement vanishes is made here.
-/

namespace VPSP.RadialTwistMidpointCausticTubeDecomposition

open Set MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPosteriorDenominatorSpatialModulus
open VPSP.RadialTwistCausticRadiusSummability
open VPSP.RadialTwistCausticTubeDisjointness
open VPSP.RadialTwistMidpointCircleSeriesTannery

noncomputable section

/-- The actual source annulus selected for one integer-phase caustic circle.
Nonphysical and radius-zero phases contribute the empty set. -/
def physicalIntegerCircleSourceTube
    (κ : ℝ) (hκ : 0 < κ) (n : ℤ) : Set (ℝ × ℝ) :=
  if _hR : 0 < integerCausticRadiusSq κ n then
    {x | |Real.sqrt (radiusSquared x) -
        Real.sqrt (integerCausticRadiusSq κ n)| <
      physicalIntegerCircleTubeWidth κ hκ n}
  else ∅

theorem measurableSet_physicalIntegerCircleSourceTube
    {κ : ℝ} (hκ : 0 < κ) (n : ℤ) :
    MeasurableSet (physicalIntegerCircleSourceTube κ hκ n) := by
  unfold physicalIntegerCircleSourceTube
  split_ifs
  · have hrs : Measurable (fun x : ℝ × ℝ => radiusSquared x) := by
      unfold radiusSquared
      fun_prop
    exact measurableSet_lt
      (((hrs.sqrt.sub measurable_const).abs)) measurable_const
  · exact MeasurableSet.empty

private theorem sourceTube_sqRadius_close
    {κ : ℝ} (hκ : 0 < κ) {n : ℤ} {x : ℝ × ℝ}
    (hx : x ∈ physicalIntegerCircleSourceTube κ hκ n) :
    |radiusSquared x - integerCausticRadiusSq κ n| < Real.pi / κ := by
  let R := integerCausticRadiusSq κ n
  have hR : 0 < R := by
    unfold physicalIntegerCircleSourceTube at hx
    split_ifs at hx with hpos
    · exact hpos
    · simp at hx
  let r := Real.sqrt R
  let s := Real.sqrt (radiusSquared x)
  have hr : 0 < r := Real.sqrt_pos.2 hR
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hxsq : s ^ 2 = radiusSquared x := by
    exact Real.sq_sqrt (by unfold radiusSquared; positivity)
  have hrsq : r ^ 2 = R := Real.sq_sqrt hR.le
  have hnear : |s - r| < physicalIntegerCircleTubeWidth κ hκ n := by
    unfold physicalIntegerCircleSourceTube at hx
    rw [dif_pos hR] at hx
    exact hx
  rcases physicalIntegerCircleTubeWidth_spec hκ n hR with
    ⟨hδ, hδHalf, hδLattice, _hInt, _hMaj⟩
  have hsr : s < 3 * r / 2 := by
    have hupper := (abs_lt.mp hnear).2
    linarith
  have hsum : 0 < s + r := by positivity
  have hsumUpper : s + r < 5 * r / 2 := by linarith
  have hfactor : |s ^ 2 - r ^ 2| = |s - r| * (s + r) := by
    rw [show s ^ 2 - r ^ 2 = (s - r) * (s + r) by ring, abs_mul,
      abs_of_pos hsum]
  have hfirst : |s - r| * (s + r) <
      physicalIntegerCircleTubeWidth κ hκ n * (s + r) :=
    mul_lt_mul_of_pos_right hnear hsum
  have hsecond :
      physicalIntegerCircleTubeWidth κ hκ n * (s + r) <
        (Real.pi / (4 * |κ| * r)) * (5 * r / 2) := by
    change physicalIntegerCircleTubeWidth κ hκ n ≤
      Real.pi / (4 * |κ| * r) at hδLattice
    have hLpos : 0 < Real.pi / (4 * |κ| * r) := by positivity
    calc
      physicalIntegerCircleTubeWidth κ hκ n * (s + r) ≤
          (Real.pi / (4 * |κ| * r)) * (s + r) := by
        exact mul_le_mul_of_nonneg_right hδLattice hsum.le
      _ < (Real.pi / (4 * |κ| * r)) * (5 * r / 2) :=
        mul_lt_mul_of_pos_left hsumUpper hLpos
  have hsimplify :
      (Real.pi / (4 * |κ| * r)) * (5 * r / 2) =
        5 * Real.pi / (8 * κ) := by
    rw [abs_of_pos hκ]
    field_simp [ne_of_gt hκ, ne_of_gt hr]
    ring
  have hfive : 5 * Real.pi / (8 * κ) < Real.pi / κ := by
    rw [show 5 * Real.pi / (8 * κ) = (5 * Real.pi / 8) / κ by ring]
    rw [div_lt_iff₀ hκ]
    field_simp [ne_of_gt hκ]
    nlinarith [Real.pi_pos]
  have hrsq' : r ^ 2 = integerCausticRadiusSq κ n := hrsq
  calc
    |radiusSquared x - integerCausticRadiusSq κ n| =
        |s ^ 2 - r ^ 2| := by rw [hxsq, hrsq']
    _ = |s - r| * (s + r) := hfactor
    _ < physicalIntegerCircleTubeWidth κ hκ n * (s + r) := hfirst
    _ < (Real.pi / (4 * |κ| * r)) * (5 * r / 2) := hsecond
    _ = 5 * Real.pi / (8 * κ) := hsimplify
    _ < Real.pi / κ := hfive

/-- Distinct proof-selected physical source tubes are genuinely disjoint.
The proof uses the exact squared-radius lattice gap, rather than assuming the
majorant witness widths happen to be separated. -/
theorem disjoint_physicalIntegerCircleSourceTube
    {κ : ℝ} (hκ : 0 < κ) {m n : ℤ} (hmn : m ≠ n) :
    Disjoint (physicalIntegerCircleSourceTube κ hκ m)
      (physicalIntegerCircleSourceTube κ hκ n) := by
  rw [Set.disjoint_left]
  intro x hxm hxn
  have hmclose := sourceTube_sqRadius_close hκ hxm
  have hnclose := sourceTube_sqRadius_close hκ hxn
  have hsep := abs_integerCausticRadiusSq_sub_ge hκ hmn
  have htri :
      |integerCausticRadiusSq κ n - integerCausticRadiusSq κ m| ≤
        |integerCausticRadiusSq κ n - radiusSquared x| +
          |radiusSquared x - integerCausticRadiusSq κ m| := by
    calc
      |integerCausticRadiusSq κ n - integerCausticRadiusSq κ m| =
          |(integerCausticRadiusSq κ n - radiusSquared x) +
            (radiusSquared x - integerCausticRadiusSq κ m)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have hnclose' :
      |integerCausticRadiusSq κ n - radiusSquared x| < Real.pi / κ := by
    simpa [abs_sub_comm] using hnclose
  exact (not_lt_of_ge hsep) <| htri.trans_lt <|
    (add_lt_add hnclose' hmclose).trans_eq (by ring)

theorem pairwise_disjoint_physicalIntegerCircleSourceTube
    {κ : ℝ} (hκ : 0 < κ) :
    Pairwise (fun m n => Disjoint
      (physicalIntegerCircleSourceTube κ hκ m)
      (physicalIntegerCircleSourceTube κ hκ n)) := by
  intro m n hmn
  exact disjoint_physicalIntegerCircleSourceTube hκ hmn

/-- Union of all proof-selected physical caustic source tubes. -/
def physicalCausticSourceTubeUnion (κ : ℝ) (hκ : 0 < κ) : Set (ℝ × ℝ) :=
  ⋃ n : ℤ, physicalIntegerCircleSourceTube κ hκ n

/-- The source region not covered by the selected caustic tubes.  It includes
the regular origin region, every noncaustic annulus, and the unbounded tail. -/
def physicalCausticSourceTubeComplement
    (κ : ℝ) (hκ : 0 < κ) : Set (ℝ × ℝ) :=
  Set.univ \ physicalCausticSourceTubeUnion κ hκ

theorem measurableSet_physicalCausticSourceTubeUnion
    {κ : ℝ} (hκ : 0 < κ) :
    MeasurableSet (physicalCausticSourceTubeUnion κ hκ) := by
  exact MeasurableSet.iUnion (fun n =>
    measurableSet_physicalIntegerCircleSourceTube hκ n)

theorem measurableSet_physicalCausticSourceTubeComplement
    {κ : ℝ} (hκ : 0 < κ) :
    MeasurableSet (physicalCausticSourceTubeComplement κ hκ) :=
  MeasurableSet.diff MeasurableSet.univ
    (measurableSet_physicalCausticSourceTubeUnion hκ)

/-- The true `sqrt(c)=ε` rescaling of the midpoint posterior denominator,
before restricting its source variable. -/
def midpointRescaledDenominatorIntegrand
    (κ ε : ℝ) (x : ℝ × ℝ) : ℝ :=
  ε * additiveGaussianKernelReal
    (ouPosteriorVariance (ε ^ 2) (1 / 2 : ℝ))
    (ouContractedInterpolation κ (ε ^ 2) (1 / 2 : ℝ) x) 0

theorem integrable_midpointRescaledDenominatorIntegrand
    {κ ε : ℝ} (hε : 0 < ε) :
    Integrable (midpointRescaledDenominatorIntegrand κ ε)
      standardGaussianMeasure := by
  have hv : 0 < ouPosteriorVariance (ε ^ 2) (1 / 2 : ℝ) :=
    ouPosteriorVariance_pos (sq_pos_of_pos hε) (by norm_num)
  exact (additiveGaussianKernelReal_integrable_source hv κ (ε ^ 2)
    (1 / 2 : ℝ) (0 : ℝ × ℝ)).const_mul ε

/-- Actual set-integral contribution of one selected physical source tube. -/
def physicalIntegerCircleSourceTubeContribution
    (κ : ℝ) (hκ : 0 < κ) (n : ℤ) (ε : ℝ) : ℝ :=
  ∫ x in physicalIntegerCircleSourceTube κ hκ n,
    midpointRescaledDenominatorIntegrand κ ε x
    ∂standardGaussianMeasure

/-- Actual countable source-tube contribution series.  Unlike the earlier
coordinate-space series, every summand here is literally a restriction of the
full posterior source integral. -/
def physicalCausticSourceTubeSeries
    (κ : ℝ) (hκ : 0 < κ) (ε : ℝ) : ℝ :=
  ∑' n : ℤ, physicalIntegerCircleSourceTubeContribution κ hκ n ε

/-- Exact countable additivity on the actual measurable union of selected
source tubes.  This is the set-integral identity missing from a merely formal
circle-wise `tsum`. -/
theorem integral_physicalCausticSourceTubeUnion_eq_tsum
    {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) :
    (∫ x in physicalCausticSourceTubeUnion κ hκ,
        midpointRescaledDenominatorIntegrand κ ε x
        ∂standardGaussianMeasure) =
      ∑' n : ℤ, ∫ x in physicalIntegerCircleSourceTube κ hκ n,
        midpointRescaledDenominatorIntegrand κ ε x
        ∂standardGaussianMeasure := by
  apply MeasureTheory.integral_iUnion
  · exact fun n => measurableSet_physicalIntegerCircleSourceTube hκ n
  · exact pairwise_disjoint_physicalIntegerCircleSourceTube hκ
  · exact (integrable_midpointRescaledDenominatorIntegrand hε).integrableOn

theorem integral_physicalCausticSourceTubeUnion_eq_series
    {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) :
    (∫ x in physicalCausticSourceTubeUnion κ hκ,
        midpointRescaledDenominatorIntegrand κ ε x
        ∂standardGaussianMeasure) =
      physicalCausticSourceTubeSeries κ hκ ε := by
  simpa [physicalCausticSourceTubeSeries,
    physicalIntegerCircleSourceTubeContribution] using
    integral_physicalCausticSourceTubeUnion_eq_tsum hκ hε

/-- Exact posterior split.  The second summand is deliberately retained: its
asymptotic control is the remaining noncaustic/complement theorem. -/
theorem integral_univ_eq_tubeUnion_add_complement
    {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) :
    (∫ x, midpointRescaledDenominatorIntegrand κ ε x
        ∂standardGaussianMeasure) =
      (∫ x in physicalCausticSourceTubeUnion κ hκ,
        midpointRescaledDenominatorIntegrand κ ε x
        ∂standardGaussianMeasure) +
      (∫ x in physicalCausticSourceTubeComplement κ hκ,
        midpointRescaledDenominatorIntegrand κ ε x
        ∂standardGaussianMeasure) := by
  have hInt := integrable_midpointRescaledDenominatorIntegrand
    (κ := κ) hε
  have hsplit := MeasureTheory.setIntegral_union
    (Set.disjoint_sdiff_right)
    (measurableSet_physicalCausticSourceTubeComplement hκ)
    hInt.integrableOn hInt.integrableOn
  simpa [physicalCausticSourceTubeComplement,
    physicalCausticSourceTubeUnion] using hsplit

/-- Exact full-posterior identification at positive refresh: disjoint caustic
tube series plus the explicitly named complement.  The theorem deliberately
does not replace the complement by zero. -/
theorem integral_univ_eq_sourceTubeSeries_add_complement
    {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) :
    (∫ x, midpointRescaledDenominatorIntegrand κ ε x
        ∂standardGaussianMeasure) =
      physicalCausticSourceTubeSeries κ hκ ε +
      (∫ x in physicalCausticSourceTubeComplement κ hκ,
        midpointRescaledDenominatorIntegrand κ ε x
        ∂standardGaussianMeasure) := by
  rw [integral_univ_eq_tubeUnion_add_complement hκ hε,
    integral_physicalCausticSourceTubeUnion_eq_series hκ hε]

end

end VPSP.RadialTwistMidpointCausticTubeDecomposition

#print axioms VPSP.RadialTwistMidpointCausticTubeDecomposition.disjoint_physicalIntegerCircleSourceTube
#print axioms VPSP.RadialTwistMidpointCausticTubeDecomposition.integral_physicalCausticSourceTubeUnion_eq_tsum
#print axioms VPSP.RadialTwistMidpointCausticTubeDecomposition.integral_univ_eq_tubeUnion_add_complement
#print axioms VPSP.RadialTwistMidpointCausticTubeDecomposition.integral_univ_eq_sourceTubeSeries_add_complement
