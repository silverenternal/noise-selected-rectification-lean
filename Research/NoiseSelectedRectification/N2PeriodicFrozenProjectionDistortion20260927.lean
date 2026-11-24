import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionWitness
import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionGaussianTail

/-! A concrete F-side lower bound on the live vertical derivative projected
to the sheet-centre active residual direction. -/

namespace VPSP.N2PeriodicFrozenProjectionDistortion20260927

open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1PeriodicMixedCodimensionGaussianTail

noncomputable section

/-- The actual periodic derivative on the vertical physical direction. -/
theorem periodic_live_vertical_derivative (s h : ℝ) :
    periodicMixedForwardDerivative (s, h) (0, 1) =
      (Real.sin (Real.pi * s), 2 * h - 1) := by
  unfold periodicMixedForwardDerivative
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  ext <;> simp

/-- Numerator of the orthogonal projection of the live vertical derivative
onto the centre sheet normal vector `(sin(πs₀),-1)`. -/
def periodicFrozenNormalProjectionNumerator (s₀ s h : ℝ) : ℝ :=
  1 + Real.sin (Real.pi * s₀) * Real.sin (Real.pi * s) - 2 * h

/-- This numerator is exactly the Euclidean pairing of the actual live
vertical derivative with the centre sheet active residual vector. -/
theorem periodic_frozenNormalProjection_eq_actual_derivative_pairing
    (s₀ s h : ℝ) :
    periodicFrozenNormalProjectionNumerator s₀ s h =
      Real.sin (Real.pi * s₀) *
          (periodicMixedForwardDerivative (s, h) (0, 1)).1 -
        (periodicMixedForwardDerivative (s, h) (0, 1)).2 := by
  rw [periodic_live_vertical_derivative]
  unfold periodicFrozenNormalProjectionNumerator
  ring

/-- On an explicit same-centre physical window, the actual projected
vertical derivative retains at least half its zero-section strength. -/
theorem periodic_frozenNormalProjection_ge_half_centre
    {s₀ s h : ℝ}
    (hphase : |Real.sin (Real.pi * s) - Real.sin (Real.pi * s₀)| ≤ 1 / 4)
    (hheight : |h| ≤ 1 / 8) :
    (1 + Real.sin (Real.pi * s₀) ^ 2) / 2 ≤
      periodicFrozenNormalProjectionNumerator s₀ s h := by
  let a := Real.sin (Real.pi * s₀)
  let d := Real.sin (Real.pi * s) - a
  have ha : |a| ≤ 1 := Real.abs_sin_le_one _
  have hd : |d| ≤ 1 / 4 := hphase
  have had : |a * d| ≤ 1 / 4 := by
    rw [abs_mul]
    calc
      |a| * |d| ≤ 1 * |d| :=
        mul_le_mul_of_nonneg_right ha (abs_nonneg d)
      _ ≤ 1 * (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hd (by norm_num)
      _ = 1 / 4 := by ring
  have hlow : -(1 / 4 : ℝ) ≤ a * d := (abs_le.mp had).1
  have hhigh : h ≤ 1 / 8 := (abs_le.mp hheight).2
  unfold periodicFrozenNormalProjectionNumerator
  dsimp [a, d] at hlow ⊢
  nlinarith [sq_nonneg (Real.sin (Real.pi * s₀))]

/-- The F-side projection numerator is strictly positive throughout the
window.  The resulting reciprocal distortion is at most two. -/
theorem periodic_frozenNormalProjection_pos_and_reciprocal_le_two
    {s₀ s h : ℝ}
    (hphase : |Real.sin (Real.pi * s) - Real.sin (Real.pi * s₀)| ≤ 1 / 4)
    (hheight : |h| ≤ 1 / 8) :
    0 < periodicFrozenNormalProjectionNumerator s₀ s h ∧
      (1 + Real.sin (Real.pi * s₀) ^ 2) /
          periodicFrozenNormalProjectionNumerator s₀ s h ≤ 2 := by
  have hbound := periodic_frozenNormalProjection_ge_half_centre hphase hheight
  have hzero : 0 < 1 + Real.sin (Real.pi * s₀) ^ 2 := by positivity
  have hlive : 0 < periodicFrozenNormalProjectionNumerator s₀ s h := by
    linarith
  refine ⟨hlive, ?_⟩
  apply (div_le_iff₀ hlive).2
  linarith

/-- A purely physical coordinate-radius caller for the preceding F-side
normal bound.  It uses the actual sine Lipschitz constant `π`. -/
theorem periodic_frozenNormalProjection_of_coordinate_window
    {s₀ s h : ℝ}
    (hs : |s - s₀| ≤ 1 / (4 * Real.pi))
    (hh : |h| ≤ 1 / 8) :
    (1 + Real.sin (Real.pi * s₀) ^ 2) / 2 ≤
      periodicFrozenNormalProjectionNumerator s₀ s h := by
  have hπ : 0 < Real.pi := Real.pi_pos
  have hsin := Real.abs_sin_sub_sin_le (Real.pi * s) (Real.pi * s₀)
  have hphase : |Real.sin (Real.pi * s) - Real.sin (Real.pi * s₀)| ≤ 1 / 4 := by
    calc
      _ ≤ |Real.pi * s - Real.pi * s₀| := hsin
      _ = Real.pi * |s - s₀| := by
        rw [← mul_sub, abs_mul, abs_of_pos hπ]
      _ ≤ Real.pi * (1 / (4 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hs hπ.le
      _ = 1 / 4 := by field_simp [hπ.ne']
  exact periodic_frozenNormalProjection_ge_half_centre hphase hh

/-- The actual Gaussian prior can only decrease under vertical displacement
from the same horizontal sheet point. -/
theorem periodic_gaussianPrior_le_same_sheet_point (s h : ℝ) :
    periodicGaussianPrior (s, h) ≤ periodicGaussianPrior (s, 0) := by
  unfold periodicGaussianPrior
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg h]

/-- The live projected-normal inverse coefficient, including the actual
physical Gaussian weight, is at most twice its zero-section counterpart on
the explicit same-centre window.  The moving tangent Jacobian of the full
inverse COV remains a separate factor. -/
theorem periodic_projectedNormal_gaussianCoefficient_le_two_zeroSection
    {s₀ s h : ℝ}
    (hphase : |Real.sin (Real.pi * s) - Real.sin (Real.pi * s₀)| ≤ 1 / 4)
    (hheight : |h| ≤ 1 / 8) :
    periodicGaussianPrior (s, h) /
        periodicFrozenNormalProjectionNumerator s₀ s h ≤
      2 * periodicGaussianPrior (s, 0) /
        (1 + Real.sin (Real.pi * s₀) ^ 2) := by
  let D := periodicFrozenNormalProjectionNumerator s₀ s h
  let D₀ := 1 + Real.sin (Real.pi * s₀) ^ 2
  have hD : 0 < D :=
    (periodic_frozenNormalProjection_pos_and_reciprocal_le_two hphase hheight).1
  have hD₀ : 0 < D₀ := by positivity
  have hDbound : D₀ ≤ 2 * D := by
    have h := periodic_frozenNormalProjection_ge_half_centre hphase hheight
    dsimp [D, D₀]
    linarith
  have hprior := periodic_gaussianPrior_le_same_sheet_point s h
  have hprior0 : 0 ≤ periodicGaussianPrior (s, 0) :=
    periodicGaussianPrior_nonneg _
  have hcross : D₀ * periodicGaussianPrior (s, h) ≤
      (2 * periodicGaussianPrior (s, 0)) * D := by
    calc
      D₀ * periodicGaussianPrior (s, h) ≤
          D₀ * periodicGaussianPrior (s, 0) :=
        mul_le_mul_of_nonneg_left hprior hD₀.le
      _ ≤ (2 * D) * periodicGaussianPrior (s, 0) :=
        mul_le_mul_of_nonneg_right hDbound hprior0
      _ = (2 * periodicGaussianPrior (s, 0)) * D := by ring
  change periodicGaussianPrior (s, h) / D ≤
    (2 * periodicGaussianPrior (s, 0)) / D₀
  exact (div_le_div_iff₀ hD hD₀).2 (by simpa [mul_comm] using hcross)

/-- Exact two-dimensional cancellation of the moving tangent factor against
the live projected-residual Gram. This is the scalar identity required to
turn the periodic projected-coordinate inverse Jacobian into `√G / D`.
Identifying these factors with the opaque canonical selected inverse remains
an independent chart-germ obligation. -/
theorem projected_tangent_over_liveGram_eq_frozen_over_vertical
    {A D G : ℝ} (hD : 0 < D) (hG : 0 < G) :
    Real.sqrt (1 + (A / D) ^ 2) /
        Real.sqrt ((A ^ 2 + D ^ 2) / G) =
      Real.sqrt G / D := by
  let T := Real.sqrt (1 + (A / D) ^ 2)
  let N := Real.sqrt ((A ^ 2 + D ^ 2) / G)
  let S := Real.sqrt G
  have hT : 0 < T := Real.sqrt_pos.2 (by positivity)
  have hS : 0 < S := Real.sqrt_pos.2 hG
  have hN : 0 < N := Real.sqrt_pos.2 (div_pos (by positivity) hG)
  have hT2 : T ^ 2 = 1 + (A / D) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hN2 : N ^ 2 = (A ^ 2 + D ^ 2) / G :=
    Real.sq_sqrt (div_nonneg (by positivity) hG.le)
  have hS2 : S ^ 2 = G := Real.sq_sqrt hG.le
  have hcancel : N * S = D * T := by
    have hsq : (N * S) ^ 2 = (D * T) ^ 2 := by
      rw [mul_pow, mul_pow, hN2, hS2, hT2]
      field_simp [hD.ne', hG.ne']
      ring
    nlinarith [mul_pos hN hS, mul_pos hD hT]
  change T / N = S / D
  exact (div_eq_div_iff hN.ne' hD.ne').2 (by nlinarith [hcancel])

end
end VPSP.N2PeriodicFrozenProjectionDistortion20260927

#print axioms VPSP.N2PeriodicFrozenProjectionDistortion20260927.periodic_live_vertical_derivative
#print axioms VPSP.N2PeriodicFrozenProjectionDistortion20260927.periodic_frozenNormalProjection_eq_actual_derivative_pairing
#print axioms VPSP.N2PeriodicFrozenProjectionDistortion20260927.periodic_frozenNormalProjection_ge_half_centre
#print axioms VPSP.N2PeriodicFrozenProjectionDistortion20260927.periodic_frozenNormalProjection_pos_and_reciprocal_le_two
#print axioms VPSP.N2PeriodicFrozenProjectionDistortion20260927.periodic_frozenNormalProjection_of_coordinate_window
#print axioms VPSP.N2PeriodicFrozenProjectionDistortion20260927.periodic_projectedNormal_gaussianCoefficient_le_two_zeroSection
#print axioms VPSP.N2PeriodicFrozenProjectionDistortion20260927.projected_tangent_over_liveGram_eq_frozen_over_vertical
