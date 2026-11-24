import Research.NoiseSelectedRectification.N2PeriodicActualSheetChartModelIdentification20260927

/-! Periodically translated physical sheet charts recenter to the same
canonical image coordinates. This is an actual-chart geometric obstruction to
inferring image occupancy from disjoint physical sources alone; it is not a
claim about which sources the opaque original Lindelöf allocation selected. -/

namespace VPSP.N2PeriodicActualChartRecenteredOverlap20260927

open Set Metric MeasureTheory
open scoped ENNReal
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicSheetDerivative
open VPSP.P2NSRSPeriodicNormalGram
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P2NSRSLocalCOVCell
open VPSP.N2PeriodicSheetCenteredChartModelSupport20260927
open VPSP.N2PeriodicActualSheetChartModelIdentification20260927
open VPSP.N2PeriodicCanonicalSelectedSafeWindow20260927
open VPSP.N2PeriodicOriginalSheetCommonDensityBound20260927

noncomputable section

private theorem sine_even_integer_pi (n : ℤ) :
    Real.sin (Real.pi * ((2*n : ℤ) : ℝ)) = 0 := by
  rw [mul_comm]
  exact Real.sin_int_mul_pi (2*n)

/-- Every even-integer-translated *actual* canonical sheet chart sends its
physical centre to the same point, the origin of the common image plane. -/
theorem actual_periodic_sheet_chart_even_centre_eq_zero (n : ℤ) :
    localCOVCellChart periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      (pairToPlane (periodicSheetPoint ((2*n : ℤ) : ℝ)))
      (canonicalTargetToAmbient periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        (pairToPlane (periodicSheetPoint ((2*n : ℤ) : ℝ))))
      (pairToPlane (((2*n : ℤ) : ℝ),0)) = 0 := by
  rw [periodic_actual_canonical_sheet_chart_eq_model]
  simp [periodicSheetCenteredChartModel, pairToPlane]

/-- The actual canonical chart, not an auxiliary projected chart, is
identical after any even-integer physical translation of the sheet base. -/
theorem actual_periodic_sheet_chart_even_translation
    (n : ℤ) (u h : ℝ) :
    localCOVCellChart periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      (pairToPlane (periodicSheetPoint ((2*n : ℤ) : ℝ)))
      (canonicalTargetToAmbient periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        (pairToPlane (periodicSheetPoint ((2*n : ℤ) : ℝ))))
      (pairToPlane ((((2*n : ℤ) : ℝ)+u),h)) =
    localCOVCellChart periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      (pairToPlane (periodicSheetPoint 0))
      (canonicalTargetToAmbient periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        (pairToPlane (periodicSheetPoint 0)))
      (pairToPlane (u,h)) := by
  rw [periodic_actual_canonical_sheet_chart_eq_model,
    periodic_actual_canonical_sheet_chart_eq_model]
  have hs : Real.sin (Real.pi * (2 * (n : ℝ))) = 0 := by
    convert sine_even_integer_pi n using 1 <;> push_cast <;> ring
  simp [periodicSheetCenteredChartModel, hs]

def actualEvenSheetChartBallImage (n : ℤ) : Set Plane :=
  localCOVCellChart periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    (pairToPlane (periodicSheetPoint ((2*n : ℤ) : ℝ)))
    (canonicalTargetToAmbient periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      (pairToPlane (periodicSheetPoint ((2*n : ℤ) : ℝ)))) ''
    Metric.ball (pairToPlane (((2*n : ℤ) : ℝ),0)) (1/4)

/-- The physical source balls used in the image-overlap witness are genuinely
pairwise disjoint. Their images overlap because each canonical chart resets
its own sheet centre, not because the physical sources overlap. -/
theorem evenTranslatedPhysicalBalls_disjoint
    (n m : ℤ) (hnm : n ≠ m) :
    Disjoint (Metric.ball (pairToPlane (((2*n : ℤ) : ℝ),0)) (1/4))
      (Metric.ball (pairToPlane (((2*m : ℤ) : ℝ),0)) (1/4)) := by
  rw [Set.disjoint_left]
  intro z hn hm
  have hnc := periodic_sheetCentre_ball_coordinates
    (p := planeToPair z) (s₀ := (((2*n:ℤ):ℝ))) (r := (1/4:ℝ))
    (by simpa only [pairToPlane_planeToPair, Metric.mem_ball] using hn)
  have hmc := periodic_sheetCentre_ball_coordinates
    (p := planeToPair z) (s₀ := (((2*m:ℤ):ℝ))) (r := (1/4:ℝ))
    (by simpa only [pairToPlane_planeToPair, Metric.mem_ball] using hm)
  rcases lt_or_gt_of_ne hnm with hlt | hgt
  · have hgap : ((n:ℝ) + 1) ≤ (m:ℝ) := by
      exact_mod_cast (show n + 1 ≤ m by omega)
    have h₁ := (abs_lt.mp hnc.1)
    have h₂ := (abs_lt.mp hmc.1)
    push_cast at h₁ h₂
    linarith
  · have hgap : ((m:ℝ) + 1) ≤ (n:ℝ) := by
      exact_mod_cast (show m + 1 ≤ n by omega)
    have h₁ := (abs_lt.mp hnc.1)
    have h₂ := (abs_lt.mp hmc.1)
    push_cast at h₁ h₂
    linarith

#print axioms evenTranslatedPhysicalBalls_disjoint

private theorem even_translation_ball_distance (n : ℤ) (u h : ℝ) :
    dist (pairToPlane ((((2*n : ℤ) : ℝ)+u),h))
      (pairToPlane (((2*n : ℤ) : ℝ),0)) = ‖pairToPlane (u,h)‖ := by
  rw [dist_eq_norm]
  have hsub : pairToPlane ((((2*n : ℤ) : ℝ)+u),h) -
      pairToPlane (((2*n : ℤ) : ℝ),0) = pairToPlane (u,h) := by
    rw [← pairToPlaneLinear_apply, ← pairToPlaneLinear_apply,
      ← pairToPlaneLinear_apply, ← map_sub]
    congr 1
    ext <;> simp
  rw [hsub]

/-- The actual image of one fixed physical ball is contained in every
even-integer translated sheet chart image. The physical balls can be made
pairwise disjoint while their chart images overlap on this entire set. -/
theorem actualEvenSheetChartBallImage_zero_subset (n : ℤ) :
    actualEvenSheetChartBallImage 0 ⊆ actualEvenSheetChartBallImage n := by
  intro w hw
  obtain ⟨z,hz,rfl⟩ := hw
  let u := (planeToPair z).1
  let h := (planeToPair z).2
  have hzpair : z = pairToPlane (u,h) := by
    exact (pairToPlane_planeToPair z).symm
  have hbase : ‖pairToPlane (u,h)‖ < 1/4 := by
    simp only [Metric.mem_ball, mul_zero, Int.cast_zero] at hz
    rw [hzpair, show pairToPlane ((0:ℝ),0) = 0 by simp [pairToPlane],
      dist_zero_right] at hz
    exact hz
  refine ⟨pairToPlane ((((2*n : ℤ) : ℝ)+u),h), ?_, ?_⟩
  · change dist (pairToPlane ((((2*n : ℤ) : ℝ)+u),h))
      (pairToPlane (((2*n : ℤ) : ℝ),0)) < 1/4
    rw [even_translation_ball_distance]
    exact hbase
  · rw [hzpair]
    have hzero : (((2 * (0:ℤ) : ℤ) : ℝ)) = 0 := by norm_num
    rw [hzero]
    exact actual_periodic_sheet_chart_even_translation n u h

def commonChartOpenRectangle : Set Plane :=
  planeToPair ⁻¹' ((Ioo (-(1/8 : ℝ)) (1/8)) ×ˢ (Ioo (0:ℝ) (1/16)))

theorem isOpen_commonChartOpenRectangle : IsOpen commonChartOpenRectangle := by
  exact (isOpen_Ioo.prod isOpen_Ioo).preimage continuous_planeToPair

theorem commonChartOpenRectangle_nonempty : commonChartOpenRectangle.Nonempty := by
  refine ⟨pairToPlane (0,1/32), ?_⟩
  simp [commonChartOpenRectangle, planeToPair_pairToPlane, Set.mem_prod]
  norm_num

theorem commonChartOpenRectangle_volume_pos :
    0 < volume commonChartOpenRectangle :=
  isOpen_commonChartOpenRectangle.measure_pos volume
    commonChartOpenRectangle_nonempty

theorem commonChartOpenRectangle_subset_closedBall_one :
    commonChartOpenRectangle ⊆ Metric.closedBall (0:Plane) 1 := by
  intro w hw
  let u := (planeToPair w).1
  let v := (planeToPair w).2
  have hu : u ∈ Ioo (-(1/8 : ℝ)) (1/8) := hw.1
  have hv : v ∈ Ioo (0:ℝ) (1/16) := hw.2
  have hpair : w = pairToPlane (u,v) := (pairToPlane_planeToPair w).symm
  have huabs : |u| < 1/8 := abs_lt.mpr hu
  have husq : u^2 < 1/64 := by
    have hmul : 0 < (1/8-|u|)*(1/8+|u|) :=
      mul_pos (by linarith) (by linarith [abs_nonneg u])
    nlinarith [sq_abs u]
  have hvsq : v^2 < 1/256 := by
    have hmul : 0 < (1/16-v)*(1/16+v) :=
      mul_pos (by linarith [hv.2]) (by linarith [hv.1])
    nlinarith
  have hsq := norm_sq_pairToPlane u v
  rw [Metric.mem_closedBall, dist_zero_right, hpair]
  nlinarith [norm_nonneg (pairToPlane (u,v))]

theorem integrable_commonChartOpenRectangle_indicator_one :
    Integrable (commonChartOpenRectangle.indicator (fun _ : Plane => (1:ℝ))) volume := by
  have hfinite : volume commonChartOpenRectangle ≠ ∞ := by
    exact (lt_of_le_of_lt (measure_mono commonChartOpenRectangle_subset_closedBall_one)
      measure_closedBall_lt_top).ne
  exact (integrableOn_const (s := commonChartOpenRectangle) hfinite).integrable_indicator
    isOpen_commonChartOpenRectangle.measurableSet

#print axioms integrable_commonChartOpenRectangle_indicator_one

/-- A positive-volume open rectangle belongs to every periodically
translated actual canonical chart image. -/
theorem commonChartOpenRectangle_subset_actualEvenSheetChartBallImage
    (n : ℤ) :
    commonChartOpenRectangle ⊆ actualEvenSheetChartBallImage n := by
  intro w hw
  apply actualEvenSheetChartBallImage_zero_subset n
  let u := (planeToPair w).1
  let v := (planeToPair w).2
  have hu : u ∈ Ioo (-(1/8 : ℝ)) (1/8) := hw.1
  have hv : v ∈ Ioo (0:ℝ) (1/16) := hw.2
  let f : ℝ → ℝ := fun t => t*(1-t)
  have hvIcc : v ∈ Icc (f 0) (f (1/8)) := by
    dsimp [f]
    constructor
    · linarith [hv.1]
    · norm_num
      linarith [hv.2]
  obtain ⟨h, hhIcc, hEq⟩ :=
    (intermediate_value_Icc (a := (0:ℝ)) (b := (1/8:ℝ))
      (by norm_num) (by fun_prop : ContinuousOn f (Icc 0 (1/8)))) hvIcc
  have hh : 0 < h ∧ h < 1/8 := by
    constructor
    · by_contra hnot
      have hzero : h=0 := by linarith [hhIcc.1]
      rw [hzero] at hEq
      dsimp [f] at hEq
      linarith [hv.1]
    · by_contra hnot
      have hone : h=1/8 := by linarith [hhIcc.2]
      rw [hone] at hEq
      dsimp [f] at hEq
      norm_num at hEq
      linarith [hv.2]
  have hnorm : ‖pairToPlane (u,h)‖ < 1/4 := by
    have huabs : |u| < 1/8 := abs_lt.mpr hu
    have husq : u^2 < 1/64 := by
      have hmul : 0 < (1/8-|u|)*(1/8+|u|) :=
        mul_pos (by linarith) (by linarith [abs_nonneg u])
      nlinarith [sq_abs u]
    have hhsq : h^2 < 1/64 := by
      have hmul : 0 < (1/8-h)*(1/8+h) :=
        mul_pos (by linarith [hh.2]) (by linarith [hh.1])
      nlinarith
    have hsq := norm_sq_pairToPlane u h
    nlinarith [norm_nonneg (pairToPlane (u,h))]
  have hball : pairToPlane (u,h) ∈ Metric.ball (pairToPlane (0,0)) (1/4) := by
    rw [Metric.mem_ball, show pairToPlane (0,0)=0 by simp [pairToPlane],
      dist_zero_right]
    exact hnorm
  refine ⟨pairToPlane (u,h), ?_, ?_⟩
  · simpa [actualEvenSheetChartBallImage] using hball
  · rw [periodic_actual_canonical_sheet_chart_eq_model]
    have hwEq : w = pairToPlane (u,v) := by
      exact (pairToPlane_planeToPair w).symm
    rw [hwEq]
    simpa [periodicSheetCenteredChartModel, f] using
      congrArg (fun t : ℝ => pairToPlane (u,t)) hEq

def actualEvenSheetChartImageOccupancy (w : Plane) : ℝ≥0∞ :=
  ∑' n : ℕ,
    (actualEvenSheetChartBallImage (n:ℤ)).indicator
      (fun _ => (1:ℝ≥0∞)) w

theorem actualEvenSheetChartImageOccupancy_eq_top_on_rectangle
    {w : Plane} (hw : w ∈ commonChartOpenRectangle) :
    actualEvenSheetChartImageOccupancy w = ∞ := by
  unfold actualEvenSheetChartImageOccupancy
  have hterm : ∀ n : ℕ,
      (actualEvenSheetChartBallImage (n:ℤ)).indicator
        (fun _ => (1:ℝ≥0∞)) w = 1 := by
    intro n
    exact Set.indicator_of_mem
      (commonChartOpenRectangle_subset_actualEvenSheetChartBallImage (n:ℤ) hw) _
  simp_rw [hterm]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

/-- Even with pairwise physically translated charts, their common
positive-volume image rectangle has infinite pointwise occupancy. -/
theorem actualEvenSheetChartImageOccupancy_eq_top_on_positive_volume_set :
    0 < volume {w | actualEvenSheetChartImageOccupancy w = ∞} := by
  have hsubset : commonChartOpenRectangle ⊆
      {w | actualEvenSheetChartImageOccupancy w = ∞} := by
    intro w hw
    exact actualEvenSheetChartImageOccupancy_eq_top_on_rectangle hw
  exact commonChartOpenRectangle_volume_pos.trans_le (measure_mono hsubset)

/-- A bounded, integrable indicator weight on the common image rectangle
already gives an infinite weighted occupancy integral for this explicit
actual-chart family. -/
theorem actualEvenSheetChartImageOccupancy_weighted_lintegral_eq_top :
    (∫⁻ w : Plane,
      actualEvenSheetChartImageOccupancy w *
        commonChartOpenRectangle.indicator (fun _ => (1:ℝ≥0∞)) w ∂volume) = ∞ := by
  have hmeas : MeasurableSet commonChartOpenRectangle :=
    isOpen_commonChartOpenRectangle.measurableSet
  have hle : ∀ w : Plane,
      commonChartOpenRectangle.indicator (fun _ => (∞:ℝ≥0∞)) w ≤
        actualEvenSheetChartImageOccupancy w *
          commonChartOpenRectangle.indicator (fun _ => (1:ℝ≥0∞)) w := by
    intro w
    by_cases hw : w ∈ commonChartOpenRectangle
    · simp [Set.indicator_of_mem hw,
        actualEvenSheetChartImageOccupancy_eq_top_on_rectangle hw]
    · simp [Set.indicator_of_notMem hw]
  have hleft : (∫⁻ w : Plane,
      commonChartOpenRectangle.indicator (fun _ => (∞:ℝ≥0∞)) w ∂volume) = ∞ := by
    rw [lintegral_indicator hmeas]
    simp [lintegral_const, commonChartOpenRectangle_volume_pos.ne']
  have hbound := lintegral_mono (μ := (volume : Measure Plane)) hle
  rw [hleft] at hbound
  exact top_unique hbound

/-- The very same compactly supported `g_q` used to dominate the safe
original selected cells has infinite weighted occupancy for this explicit
disjoint translated family of genuine periodic canonical charts. -/
theorem actualEvenSheetChartImageOccupancy_commonGqMajorant_lintegral_eq_top
    (q : ℕ) :
    (∫⁻ w : Plane, actualEvenSheetChartImageOccupancy w *
      ENNReal.ofReal (periodicSheetCommonImageMajorant q 4 w) ∂volume) = ∞ := by
  have hmeas : MeasurableSet commonChartOpenRectangle :=
    isOpen_commonChartOpenRectangle.measurableSet
  have hC : 0 < periodicSheetCommonGqConstant q := by
    unfold periodicSheetCommonGqConstant
    positivity
  have hle : ∀ w : Plane,
      commonChartOpenRectangle.indicator (fun _ => (∞:ℝ≥0∞)) w ≤
        actualEvenSheetChartImageOccupancy w *
          ENNReal.ofReal (periodicSheetCommonImageMajorant q 4 w) := by
    intro w
    by_cases hw : w ∈ commonChartOpenRectangle
    · have hw4 : w ∈ Metric.closedBall (0:Plane) 4 := by
        have hw1 := commonChartOpenRectangle_subset_closedBall_one hw
        change dist w 0 ≤ 4
        change dist w 0 ≤ 1 at hw1
        linarith
      rw [Set.indicator_of_mem hw,
        actualEvenSheetChartImageOccupancy_eq_top_on_rectangle hw]
      rw [periodicSheetCommonImageMajorant,
        Set.indicator_of_mem hw4]
      rw [ENNReal.top_mul (ENNReal.ofReal_pos.mpr hC).ne']
    · simp [Set.indicator_of_notMem hw]
  have hleft : (∫⁻ w : Plane,
      commonChartOpenRectangle.indicator (fun _ => (∞:ℝ≥0∞)) w ∂volume) = ∞ := by
    rw [lintegral_indicator hmeas]
    simp [lintegral_const, commonChartOpenRectangle_volume_pos.ne']
  have hbound := lintegral_mono (μ := (volume : Measure Plane)) hle
  rw [hleft] at hbound
  exact top_unique hbound

#print axioms actualEvenSheetChartImageOccupancy_commonGqMajorant_lintegral_eq_top

#print axioms actualEvenSheetChartImageOccupancy_weighted_lintegral_eq_top

#print axioms actualEvenSheetChartImageOccupancy_eq_top_on_rectangle
#print axioms actualEvenSheetChartImageOccupancy_eq_top_on_positive_volume_set

#print axioms commonChartOpenRectangle_volume_pos
#print axioms commonChartOpenRectangle_subset_actualEvenSheetChartBallImage

#print axioms actualEvenSheetChartBallImage_zero_subset

#print axioms actual_periodic_sheet_chart_even_centre_eq_zero
#print axioms actual_periodic_sheet_chart_even_translation

end
end VPSP.N2PeriodicActualChartRecenteredOverlap20260927
