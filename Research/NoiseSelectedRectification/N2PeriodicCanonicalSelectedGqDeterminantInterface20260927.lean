import Research.NoiseSelectedRectification.N2PeriodicCanonicalSelectedSafeWindow20260927
import Research.NoiseSelectedRectification.N2SelectedCellPhysicalInverseCOV20260926
import Research.NoiseSelectedRectification.N2SelectedCellInverseJacobianLocalBound20260926

/-! Exact reduction of the original canonical selected-cell physical Gq
bridge to one determinant calculation in the original selected chart. -/

namespace VPSP.N2PeriodicCanonicalSelectedGqDeterminantInterface20260927

set_option maxHeartbeats 800000

open Set
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.N2SelectedCellGapGeometry20260926
open VPSP.N2WithinCellAffineGap20260926
open VPSP.N2SelectedCellPhysicalInverseCOV20260926
open VPSP.N2SelectedCellInverseJacobianLocalBound20260926
open VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.N2PeriodicCanonicalSelectedSafeWindow20260927
open VPSP.N2PeriodicFrozenProjectionDistortion20260927

noncomputable section

def periodicOriginalSelectedInverse
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ)
    (w : Plane) : Plane :=
  selectedCellPhysicalInverse periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n w

def periodicOriginalSelectedJacobian
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ)
    (w : Plane) : ℝ :=
  selectedCellInverseJacobian periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n w

theorem periodicOriginalSelectedInverse_mem_cell
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ)
    {w : Plane}
    (hw : w ∈ selectedCellChartImage periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n) :
    periodicOriginalSelectedInverse hnonescape hne n w ∈
      nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n := by
  rw [← selectedCellPhysicalInverse_image_eq_cell periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n]
  exact ⟨w, hw, rfl⟩

theorem periodicOriginalSelectedInverse_frozenD_pos
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (s₀ : ℝ)
    (hcentre : (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 =
        pairToPlane (s₀, 0))
    (hrheight : periodicOriginalSelectedRadius hnonescape hne n ≤ 1 / 8)
    (hrphase : periodicOriginalSelectedRadius hnonescape hne n ≤
      1 / (4 * Real.pi))
    {w : Plane}
    (hw : w ∈ selectedCellChartImage periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n) :
    0 < periodicFrozenNormalProjectionNumerator s₀
      (planeToPair (periodicOriginalSelectedInverse hnonescape hne n w)).1
      (planeToPair (periodicOriginalSelectedInverse hnonescape hne n w)).2 := by
  let z := periodicOriginalSelectedInverse hnonescape hne n w
  have hz := periodicOriginalSelectedInverse_mem_cell hnonescape hne n hw
  have hwindow := periodic_originalSelectedSheetCell_fside_window hnonescape hne n
    s₀ hcentre hrheight hrphase hz
  exact (periodic_frozenNormalProjection_pos_and_reciprocal_le_two
    (by
      have hπ : 0 < Real.pi := Real.pi_pos
      calc
        |Real.sin (Real.pi * (planeToPair z).1) - Real.sin (Real.pi * s₀)| ≤
            |Real.pi * (planeToPair z).1 - Real.pi * s₀| :=
              Real.abs_sin_sub_sin_le _ _
        _ = Real.pi * |(planeToPair z).1 - s₀| := by
          rw [← mul_sub, abs_mul, abs_of_pos hπ]
        _ ≤ Real.pi * (1 / (4 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hwindow.1 hπ.le
        _ = 1 / 4 := by field_simp [hπ.ne']) hwindow.2).1

def periodicOriginalSelectedForwardDet
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ)
    (w : Plane) : ℝ :=
  |(localCOVCellDerivative periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    (nearLevelCanonicalAllocationBase periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n : Plane)
    (nearLevelCanonicalAllocationTargetToAmbient periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)
    (periodicOriginalSelectedInverse hnonescape hne n w)).det|

theorem periodicOriginalSelectedForwardDet_pos
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ)
    {w : Plane}
    (hw : w ∈ selectedCellChartImage periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n) :
    0 < periodicOriginalSelectedForwardDet hnonescape hne n w := by
  have hfloor := selectedCellDeterminantFloor_le_forwardJacobian
    periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n w hw
  exact (selectedCellDeterminantFloor_pos periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).trans_le hfloor

theorem reciprocal_eq_sqrt_div_iff_det_eq_div_sqrt
    {det D G : ℝ} (hdet : 0 < det) (hD : 0 < D) (hG : 0 < G) :
    det⁻¹ = Real.sqrt G / D ↔ det = D / Real.sqrt G := by
  have hS : 0 < Real.sqrt G := Real.sqrt_pos.2 hG
  constructor
  · intro h
    have hmul := (eq_div_iff (ne_of_gt hD)).1 h
    have hdetmul : det * Real.sqrt G = D := by
      have h' := congrArg (fun t : ℝ => det * t) hmul
      field_simp [ne_of_gt hdet] at h'
      nlinarith
    exact (eq_div_iff (ne_of_gt hS)).2 hdetmul
  · intro h
    have hmul := (eq_div_iff (ne_of_gt hS)).1 h
    apply (eq_div_iff (ne_of_gt hD)).2
    have h' := congrArg (fun t : ℝ => det⁻¹ * t) hmul
    field_simp [ne_of_gt hdet] at h' ⊢
    nlinarith

/-- This iff is the minimal actual-chart interface. All quantities on both
sides use the original canonical selected inverse and its original COV
derivative; the remaining forward-determinant equality is not assumed. -/
theorem periodicOriginalSelectedJacobian_eq_scalar_iff_forwardDet
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (s₀ : ℝ)
    (hcentre : (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 =
        pairToPlane (s₀, 0))
    (hrheight : periodicOriginalSelectedRadius hnonescape hne n ≤ 1 / 8)
    (hrphase : periodicOriginalSelectedRadius hnonescape hne n ≤
      1 / (4 * Real.pi))
    {w : Plane}
    (hw : w ∈ selectedCellChartImage periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n) :
    let z := periodicOriginalSelectedInverse hnonescape hne n w
    let D := periodicFrozenNormalProjectionNumerator s₀
      (planeToPair z).1 (planeToPair z).2
    let G := 1 + Real.sin (Real.pi * s₀) ^ 2
    periodicOriginalSelectedJacobian hnonescape hne n w = Real.sqrt G / D ↔
      periodicOriginalSelectedForwardDet hnonescape hne n w = D / Real.sqrt G := by
  dsimp only
  have hdet := periodicOriginalSelectedForwardDet_pos hnonescape hne n hw
  have hD := periodicOriginalSelectedInverse_frozenD_pos hnonescape hne n s₀
    hcentre hrheight hrphase hw
  have hG : 0 < 1 + Real.sin (Real.pi * s₀) ^ 2 := by positivity
  change (periodicOriginalSelectedForwardDet hnonescape hne n w)⁻¹ = _ ↔ _
  exact reciprocal_eq_sqrt_div_iff_det_eq_div_sqrt hdet hD hG

/-- The proposed direct identification of the projected scalar determinant
with the original canonical square-chart determinant is false already at a
sheet base where the sine profile is nonzero. The canonical chart is
derivative-normalized to determinant one at its centre. -/
theorem periodic_canonical_base_det_ne_projected_scalar_at_half :
    let x : Plane := pairToPlane ((1 / 2 : ℝ), 0)
    |(localCOVCellDerivative periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility x
      (canonicalTargetToAmbient periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility x) x).det| ≠
      periodicFrozenNormalProjectionNumerator (1 / 2) (1 / 2) 0 /
        Real.sqrt (1 + Real.sin (Real.pi * (1 / 2 : ℝ)) ^ 2) := by
  dsimp only
  rw [abs_det_fderiv_canonical_localCOVCellChart_base]
  have hsin : Real.sin (Real.pi * (1 / 2 : ℝ)) = 1 := by
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring]
    exact Real.sin_pi_div_two
  rw [hsin]
  simp only [periodicFrozenNormalProjectionNumerator]
  norm_num
  intro h
  have hsqrt : Real.sqrt (2 : ℝ) = 2 := by
    have hS : Real.sqrt (2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
    field_simp [hS] at h
    norm_num [Real.sin_pi_div_two] at h
  have hsq := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
  rw [hsqrt] at hsq
  norm_num at hsq

/-- The normalization factor omitted by the direct projected-coordinate
formula is `sqrt G`: algebraically `sqrt G * (sqrt G / D) = G / D`.
The second expression has the correct value one at the canonical base. -/
theorem periodic_corrected_scalar_J_eq_G_div_D
    {G D : ℝ} (hG : 0 ≤ G) (_hD : D ≠ 0) :
    Real.sqrt G * (Real.sqrt G / D) = G / D := by
  rw [← mul_div_assoc, Real.mul_self_sqrt hG]

/-- The corrected, base-compatible candidate has this exact same-chart
determinant interface. The theorem is an iff, not a proof of the candidate
determinant equality. -/
theorem periodicOriginalSelectedJacobian_eq_corrected_iff_forwardDet
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (s₀ : ℝ)
    (hcentre : (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 =
        pairToPlane (s₀, 0))
    (hrheight : periodicOriginalSelectedRadius hnonescape hne n ≤ 1 / 8)
    (hrphase : periodicOriginalSelectedRadius hnonescape hne n ≤
      1 / (4 * Real.pi))
    {w : Plane}
    (hw : w ∈ selectedCellChartImage periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n) :
    let z := periodicOriginalSelectedInverse hnonescape hne n w
    let D := periodicFrozenNormalProjectionNumerator s₀
      (planeToPair z).1 (planeToPair z).2
    let G := 1 + Real.sin (Real.pi * s₀) ^ 2
    periodicOriginalSelectedJacobian hnonescape hne n w = G / D ↔
      periodicOriginalSelectedForwardDet hnonescape hne n w = D / G := by
  dsimp only
  have hdet := periodicOriginalSelectedForwardDet_pos hnonescape hne n hw
  have hD := periodicOriginalSelectedInverse_frozenD_pos hnonescape hne n s₀
    hcentre hrheight hrphase hw
  have hG : 0 < 1 + Real.sin (Real.pi * s₀) ^ 2 := by positivity
  change (periodicOriginalSelectedForwardDet hnonescape hne n w)⁻¹ = _ ↔ _
  have h := reciprocal_eq_sqrt_div_iff_det_eq_div_sqrt hdet hD (sq_pos_of_pos hG)
  simpa [Real.sqrt_sq_eq_abs, abs_of_pos hG] using h

#print axioms VPSP.N2PeriodicCanonicalSelectedGqDeterminantInterface20260927.periodic_canonical_base_det_ne_projected_scalar_at_half
#print axioms VPSP.N2PeriodicCanonicalSelectedGqDeterminantInterface20260927.periodic_corrected_scalar_J_eq_G_div_D
#print axioms VPSP.N2PeriodicCanonicalSelectedGqDeterminantInterface20260927.periodicOriginalSelectedJacobian_eq_corrected_iff_forwardDet

#print axioms VPSP.N2PeriodicCanonicalSelectedGqDeterminantInterface20260927.periodicOriginalSelectedJacobian_eq_scalar_iff_forwardDet

end
end VPSP.N2PeriodicCanonicalSelectedGqDeterminantInterface20260927
