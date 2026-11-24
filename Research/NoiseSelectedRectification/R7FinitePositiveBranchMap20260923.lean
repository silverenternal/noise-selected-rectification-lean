import Research.NoiseSelectedRectification.R7MeasureMapFromIntegrals20260923

/-!
# Finite positive square-coordinate measure transport

This module upgrades the certified positive-half-line Bochner substitution to
an `ENNReal` `Measure.map` equality on every Borel window for which the two
restricted measures are finite.  It keeps finiteness explicit: the result does
not assert an unbounded half-line pushforward or identify an R7 posterior.
-/

namespace VPSP.R7FinitePositiveBranchMap20260923
open MeasureTheory Set
open VPSP.R7ScalarSquareGaussianCoordinate20260923
open VPSP.R7MeasureMapFromIntegrals20260923
noncomputable section

def squareMap (x : ℝ) : ℝ := x ^ 2

def source (J : Set ℝ) : Measure ℝ :=
  volume.restrict (Ioi (0 : ℝ) ∩ squareMap ⁻¹' J)

def target (J : Set ℝ) : Measure ℝ :=
  (volume.withDensity
    (fun t => ENNReal.ofReal (squareCoordinateJacobian t))).restrict J

lemma measurable_squareMap : Measurable squareMap :=
  measurable_id.pow measurable_const

lemma measurable_squareDensity :
    Measurable (fun t : ℝ => ENNReal.ofReal (squareCoordinateJacobian t)) := by
  unfold squareCoordinateJacobian
  exact ((measurable_id.sqrt.const_mul (2 : ℝ)).inv).ennreal_ofReal

lemma source_indicator_eq (J s : Set ℝ) (hJ : MeasurableSet J) :
    (∫ x, (squareMap ⁻¹' s).indicator (1 : ℝ → ℝ) x ∂source J) =
      ∫ x in Ioi (0 : ℝ), (J ∩ s).indicator (1 : ℝ → ℝ) (squareMap x) := by
  have hsq : Measurable squareMap := measurable_squareMap
  have hm : MeasurableSet (Ioi (0 : ℝ) ∩ squareMap ⁻¹' J) :=
    measurableSet_Ioi.inter (hJ.preimage hsq)
  unfold source
  rw [← integral_indicator hm]
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hi : x ∈ Ioi (0 : ℝ)
  · by_cases hj : squareMap x ∈ J
    · by_cases hsx : squareMap x ∈ s
      · simp [Set.indicator, hi, hj, hsx]
      · simp [Set.indicator, hi, hj, hsx]
    · simp [Set.indicator, hi, hj]
  · simp [Set.indicator, hi]

lemma target_indicator_eq (J s : Set ℝ) (hJ : MeasurableSet J) :
    (∫ t, s.indicator (1 : ℝ → ℝ) t ∂target J) =
      ∫ t in Ioi (0 : ℝ), squareCoordinateJacobian t *
        (J ∩ s).indicator (1 : ℝ → ℝ) t := by
  unfold target
  rw [← integral_indicator hJ]
  rw [integral_withDensity_eq_integral_toReal_smul]
  · rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [] with t
    simp only [smul_eq_mul, Set.indicator, Set.mem_inter_iff, Pi.one_apply]
    rw [ENNReal.toReal_ofReal]
    · by_cases ht : t ∈ Ioi (0 : ℝ)
      · by_cases hJt : t ∈ J
        · by_cases hst : t ∈ s <;> simp [ht, hJt, hst]
        · simp [ht, hJt]
      · have hzero : squareCoordinateJacobian t = 0 := by
          unfold squareCoordinateJacobian
          rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_gt ht)]
          norm_num
        simp [ht, hzero]
    · exact inv_nonneg.mpr (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  · exact measurable_squareDensity
  · filter_upwards [] with t
    exact ENNReal.ofReal_ne_top.lt_top

lemma indicator_transport (J s : Set ℝ) (hJ : MeasurableSet J) :
    (∫ x, (squareMap ⁻¹' s).indicator (1 : ℝ → ℝ) x ∂source J) =
      ∫ t, s.indicator (1 : ℝ → ℝ) t ∂target J := by
  rw [source_indicator_eq J s hJ, target_indicator_eq J s hJ]
  exact integral_Ioi_comp_square_eq_squareCoordinate _

theorem map_square_eq_target_of_finite (J : Set ℝ) (hJ : MeasurableSet J)
    (hsource : source J Set.univ ≠ (⊤ : ENNReal))
    (htarget : target J Set.univ ≠ (⊤ : ENNReal)) :
    Measure.map squareMap (source J) = target J := by
  apply map_eq_of_indicator_integral_eq (source J) (target J) squareMap
  · exact measurable_squareMap
  · exact hsource
  · exact htarget
  · intro s hs
    exact indicator_transport J s hJ
end
end VPSP.R7FinitePositiveBranchMap20260923

#print axioms VPSP.R7FinitePositiveBranchMap20260923.map_square_eq_target_of_finite
