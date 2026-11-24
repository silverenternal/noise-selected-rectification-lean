import Research.NoiseSelectedRectification.N2PeriodicOriginalSheetCommonDensityBound20260927

/-! Explicit scalar model of the canonical sheet-centred chart. The bound
is proved here; identifying this model with the actual canonical chart is a
separate linear-equivalence calculation and is not assumed. -/

namespace VPSP.N2PeriodicSheetCenteredChartModelSupport20260927

open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicSheetDerivative

noncomputable section

def periodicSheetCenteredChartModel (s₀ s h : ℝ) : Plane :=
  let a := Real.sin (Real.pi * s₀)
  pairToPlane (s - s₀,
    h * (1 + a * Real.sin (Real.pi * s) - h) / (1 + a ^ 2))

/-- The candidate explicit chart model has a uniform image ball for every
unit source ball about a sheet base. No periodicity or centre bound is used. -/
theorem periodicSheetCenteredChartModel_norm_lt_four
    (s₀ s h : ℝ) (hs : |s - s₀| < 1) (hh : |h| < 1) :
    ‖periodicSheetCenteredChartModel s₀ s h‖ < 4 := by
  let a := Real.sin (Real.pi * s₀)
  let b := Real.sin (Real.pi * s)
  let N := 1 + a * b - h
  let G := 1 + a ^ 2
  let u := h * N / G
  have ha : |a| ≤ 1 := Real.abs_sin_le_one _
  have hb : |b| ≤ 1 := Real.abs_sin_le_one _
  have hab : |a * b| ≤ 1 := by
    rw [abs_mul]
    calc
      |a| * |b| ≤ 1 * |b| := mul_le_mul_of_nonneg_right ha (abs_nonneg b)
      _ ≤ 1 := by simpa using hb
  have hN : |N| < 3 := by
    have htri : |1 + a * b - h| ≤ |(1 : ℝ)| + |a * b| + |h| := by
      calc
        |1 + a * b - h| ≤ |1 + a * b| + |h| := by
          simpa using (abs_sub_le (1 + a * b) 0 h)
        _ ≤ (|(1 : ℝ)| + |a * b|) + |h| := by
          simpa [add_comm, add_left_comm, add_assoc] using
            (add_le_add_right (abs_add_le (1 : ℝ) (a * b)) |h|)
    dsimp [N]
    norm_num only [abs_one] at htri
    linarith
  have hG : 1 ≤ G := by dsimp [G]; nlinarith [sq_nonneg a]
  have hGpos : 0 < G := by linarith
  have hhnonneg : 0 ≤ |h| := abs_nonneg h
  have hNnonneg : 0 ≤ |N| := abs_nonneg N
  have hprod : |h * N| < 3 := by
    rw [abs_mul]
    have hmul := mul_le_mul_of_nonneg_right hh.le hNnonneg
    nlinarith
  have hu : |u| < 3 := by
    dsimp [u]
    rw [abs_div, abs_of_pos hGpos]
    apply (div_lt_iff₀ hGpos).mpr
    have hleft := abs_nonneg (h * N)
    nlinarith
  have hsq : (s - s₀) ^ 2 < 1 := by
    have hmul : 0 < (1 - |s - s₀|) * (1 + |s - s₀|) :=
      mul_pos (by linarith) (by linarith [abs_nonneg (s - s₀)])
    nlinarith [sq_abs (s - s₀)]
  have husq : u ^ 2 < 9 := by
    have hmul : 0 < (3 - |u|) * (3 + |u|) :=
      mul_pos (by linarith) (by linarith [abs_nonneg u])
    nlinarith [sq_abs u]
  have hnorm : ‖periodicSheetCenteredChartModel s₀ s h‖ ^ 2 =
      (s - s₀) ^ 2 + u ^ 2 := by
    simpa [periodicSheetCenteredChartModel, a, b, N, G, u] using
      (norm_sq_pairToPlane (s - s₀) u)
  nlinarith [norm_nonneg (periodicSheetCenteredChartModel s₀ s h)]

#print axioms periodicSheetCenteredChartModel_norm_lt_four

end
end VPSP.N2PeriodicSheetCenteredChartModelSupport20260927
