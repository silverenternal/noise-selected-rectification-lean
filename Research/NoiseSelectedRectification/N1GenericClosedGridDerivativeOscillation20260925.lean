import Research.NoiseSelectedRectification.P2NSRSClosedGridTaylor
import Research.NoiseSelectedRectification.P2NSRSResidualCoordinateComparison

/-!
# A derived reciprocal-grid modulus for the live derivative

The original closed Taylor grid controls values but not derivative
oscillation.  This module derives the missing modulus from the existing `C²`
hypothesis, without adding a field to the fibre skeleton or changing the
existing usable-radius API.
-/

namespace VPSP.N1GenericClosedGridDerivativeOscillation20260925

open Set Metric
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1RectangularNormalGram
open VPSP.P1CleanStratumBorelPivotAtlas
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSClosedGridTaylor
open VPSP.P2NSRSPivotNormalScale

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- A closed reciprocal-grid derivative modulus, normalized by the already
derived pivot Cramer scale at the centre. -/
def IsClosedIntegerDerivativeOscillationCertificate
    (data : NSRSFibreSkeleton d m ι) (x : NSRSAmbient d) (n : ℕ) : Prop :=
  ∀ z ∈ closedBall x (((n + 1 : ℕ) : ℝ)⁻¹),
    ‖fderiv ℝ data.forward z - fderiv ℝ data.forward x‖ ≤
      gluedPivotDerivativeCramerScale data.forward x / 2

/-- `C²` continuity supplies a reciprocal-grid certificate at every centre. -/
theorem exists_closedIntegerDerivativeOscillationCertificate
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (x : NSRSAmbient d) :
    ∃ n, IsClosedIntegerDerivativeOscillationCertificate data x n := by
  let sigma := gluedPivotDerivativeCramerScale data.forward x
  have hsigma : 0 < sigma := gluedPivotDerivativeCramerScale_pos data.forward x
  have hcont : ContinuousAt (fderiv ℝ data.forward) x :=
    (hC2.continuous_fderiv (by norm_num)).continuousAt
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hcont (sigma / 2) (half_pos hsigma)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
  refine ⟨n, ?_⟩
  intro z hz
  have hzball : z ∈ ball x r := by
    rw [mem_ball]
    exact (mem_closedBall.mp hz).trans_lt (by simpa using hn)
  have hdist := hball hzball
  rw [dist_eq_norm] at hdist
  exact hdist.le

/-- The reciprocal-grid certificates are monotone under increasing the
integer index. -/
theorem closedIntegerDerivativeOscillationCertificate_mono
    (data : NSRSFibreSkeleton d m ι) (x : NSRSAmbient d) {n k : ℕ}
    (hn : IsClosedIntegerDerivativeOscillationCertificate data x n)
    (hnk : n ≤ k) :
    IsClosedIntegerDerivativeOscillationCertificate data x k := by
  intro z hz
  apply hn z
  apply closedBall_subset_closedBall ?_ hz
  rw [inv_eq_one_div, inv_eq_one_div]
  apply one_div_le_one_div_of_le
  · positivity
  · exact_mod_cast Nat.succ_le_succ hnk

/-- Least reciprocal-grid index witnessing the derived derivative modulus. -/
def canonicalClosedDerivativeOscillationIndex
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (x : NSRSAmbient d) : ℕ := by
  classical
  exact Nat.find (exists_closedIntegerDerivativeOscillationCertificate data hC2 x)

/-- The positive radius selected by the derivative-oscillation grid. -/
def canonicalClosedDerivativeOscillationRadius
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (x : NSRSAmbient d) : ℝ :=
  (((canonicalClosedDerivativeOscillationIndex data hC2 x + 1 : ℕ) : ℝ)⁻¹)

theorem canonicalClosedDerivativeOscillationRadius_pos
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (x : NSRSAmbient d) :
    0 < canonicalClosedDerivativeOscillationRadius data hC2 x := by
  unfold canonicalClosedDerivativeOscillationRadius
  positivity

theorem canonicalClosedDerivativeOscillation_spec
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (x : NSRSAmbient d) :
    ∀ z ∈ closedBall x (canonicalClosedDerivativeOscillationRadius data hC2 x),
      ‖fderiv ℝ data.forward z - fderiv ℝ data.forward x‖ ≤
        gluedPivotDerivativeCramerScale data.forward x / 2 := by
  classical
  exact Nat.find_spec (exists_closedIntegerDerivativeOscillationCertificate data hC2 x)

/-- Backward-compatible strengthening of the old usable radius: the old
radius remains a literal upper bound, while the second term is wholly
derived from `forward` and `C²`. -/
def closedGridDerivativeStrengthenedUsableRadius
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (x : NSRSAmbient d) : ℝ :=
  min (closedGridDerivedUsableRadius data hC2 x)
    (canonicalClosedDerivativeOscillationRadius data hC2 x)

theorem closedGridDerivativeStrengthenedUsableRadius_pos
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (x : NSRSAmbient d) :
    0 < closedGridDerivativeStrengthenedUsableRadius data hC2 x := by
  exact lt_min (closedGridDerivedUsableRadius_pos data hC2 x)
    (canonicalClosedDerivativeOscillationRadius_pos data hC2 x)

theorem fderiv_oscillation_le_on_strengthenedRadius
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (x z : NSRSAmbient d)
    (hz : z ∈ ball x (closedGridDerivativeStrengthenedUsableRadius data hC2 x)) :
    ‖fderiv ℝ data.forward z - fderiv ℝ data.forward x‖ ≤
      gluedPivotDerivativeCramerScale data.forward x / 2 := by
  apply canonicalClosedDerivativeOscillation_spec data hC2 x z
  apply mem_closedBall.mpr
  exact (mem_ball.mp hz).le.trans (min_le_right _ _)

/-- The derived modulus preserves half of the closed-grid Cramer lower scale
for the live forward derivative on the base normal space. -/
theorem half_cramerScale_mul_norm_le_live_fderiv_on_baseNormal
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (I : Finset (Fin m)) (x z v : NSRSAmbient d)
    (hxI : x ∈ normalPivotCell data.forward I)
    (hv : v ∈ submersionNormalSpace data.forward x)
    (hz : z ∈ ball x (closedGridDerivativeStrengthenedUsableRadius data hC2 x)) :
    gluedPivotDerivativeCramerScale data.forward x / 2 * ‖v‖ ≤
      ‖fderiv ℝ data.forward z v‖ := by
  let sigma := gluedPivotDerivativeCramerScale data.forward x
  have hbase : sigma * ‖v‖ ≤ ‖fderiv ℝ data.forward x v‖ :=
    gluedPivotDerivativeCramerScale_mul_norm_le_fderiv_on_normal_on_cell
      data.forward I x hxI v hv
  have hosc := fderiv_oscillation_le_on_strengthenedRadius data hC2 x z hz
  have happly : ‖(fderiv ℝ data.forward z - fderiv ℝ data.forward x) v‖ ≤
      sigma / 2 * ‖v‖ := by
    exact (ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right hosc (norm_nonneg v))
  have htriangle : ‖fderiv ℝ data.forward x v‖ ≤
      ‖fderiv ℝ data.forward z v‖ +
        ‖(fderiv ℝ data.forward z - fderiv ℝ data.forward x) v‖ := by
    calc
      ‖fderiv ℝ data.forward x v‖ =
          ‖fderiv ℝ data.forward z v -
            (fderiv ℝ data.forward z - fderiv ℝ data.forward x) v‖ := by
        congr 1
        simp
      _ ≤ ‖fderiv ℝ data.forward z v‖ +
          ‖(fderiv ℝ data.forward z - fderiv ℝ data.forward x) v‖ :=
        norm_sub_le _ _
  dsimp [sigma] at hbase happly ⊢
  nlinarith

/-- The same modulus preserves half of the Cramer scale for the frozen
projected residual derivative.  This is the quantitative stable-submersion
input needed before converting singular-value lower bounds into a Gram
determinant comparison. -/
theorem half_cramerScale_mul_norm_le_frozenResidual_fderiv_on_baseNormal
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (I : Finset (Fin m)) (x z v : NSRSAmbient d)
    (hxI : x ∈ normalPivotCell data.forward I)
    (hv : v ∈ submersionNormalSpace data.forward x)
    (hz : z ∈ ball x (closedGridDerivativeStrengthenedUsableRadius data hC2 x)) :
    gluedPivotDerivativeCramerScale data.forward x / 2 * ‖v‖ ≤
      ‖fderiv ℝ (derivativeRangeResidual data.forward x) z v‖ := by
  let A := fderiv ℝ data.forward x
  let P := derivativeRangeProjection A
  let sigma := gluedPivotDerivativeCramerScale data.forward x
  have hB (y : NSRSAmbient d) :
      fderiv ℝ (derivativeRangeResidual data.forward x) y =
        P.comp (fderiv ℝ data.forward y) := by
    change fderiv ℝ (fun w => P (data.forward w)) y = _
    exact (P.hasFDerivAt.comp y
      ((hC2.of_le (by norm_num)).differentiable one_ne_zero y).hasFDerivAt).fderiv
  have hbase : sigma * ‖v‖ ≤
      ‖fderiv ℝ (derivativeRangeResidual data.forward x) x v‖ := by
    rw [hB]
    change sigma * ‖v‖ ≤ ‖P (A v)‖
    rw [show ‖P (A v)‖ = ‖A v‖ by
      exact norm_derivativeRangeProjection_comp_apply A v]
    exact gluedPivotDerivativeCramerScale_mul_norm_le_fderiv_on_normal_on_cell
      data.forward I x hxI v hv
  have hosc := fderiv_oscillation_le_on_strengthenedRadius data hC2 x z hz
  have hdiff :
      ‖fderiv ℝ (derivativeRangeResidual data.forward x) z v -
        fderiv ℝ (derivativeRangeResidual data.forward x) x v‖ ≤
          sigma / 2 * ‖v‖ := by
    rw [hB, hB]
    change ‖P (fderiv ℝ data.forward z v) - P (fderiv ℝ data.forward x v)‖ ≤ _
    rw [← map_sub]
    calc
      ‖P (fderiv ℝ data.forward z v - fderiv ℝ data.forward x v)‖ ≤
          ‖P‖ * ‖fderiv ℝ data.forward z v - fderiv ℝ data.forward x v‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖fderiv ℝ data.forward z v - fderiv ℝ data.forward x v‖ := by
        gcongr
        exact Submodule.orthogonalProjectionOnto_norm_le A.toLinearMap.range
      _ ≤ sigma / 2 * ‖v‖ := by
        rw [one_mul, ← sub_apply]
        exact (ContinuousLinearMap.le_opNorm _ v).trans
          (mul_le_mul_of_nonneg_right hosc (norm_nonneg v))
  have htriangle :
      ‖fderiv ℝ (derivativeRangeResidual data.forward x) x v‖ ≤
        ‖fderiv ℝ (derivativeRangeResidual data.forward x) z v‖ +
          ‖fderiv ℝ (derivativeRangeResidual data.forward x) z v -
            fderiv ℝ (derivativeRangeResidual data.forward x) x v‖ := by
    calc
      ‖fderiv ℝ (derivativeRangeResidual data.forward x) x v‖ =
          ‖fderiv ℝ (derivativeRangeResidual data.forward x) z v -
            (fderiv ℝ (derivativeRangeResidual data.forward x) z v -
              fderiv ℝ (derivativeRangeResidual data.forward x) x v)‖ := by
        congr 1
        abel
      _ ≤ _ := norm_sub_le _ _
  change sigma / 2 * ‖v‖ ≤ _
  calc
    sigma / 2 * ‖v‖ = sigma * ‖v‖ - sigma / 2 * ‖v‖ := by ring
    _ ≤ ‖fderiv ℝ (derivativeRangeResidual data.forward x) x v‖ -
        ‖fderiv ℝ (derivativeRangeResidual data.forward x) z v -
          fderiv ℝ (derivativeRangeResidual data.forward x) x v‖ :=
      sub_le_sub hbase hdiff
    _ ≤ ‖fderiv ℝ (derivativeRangeResidual data.forward x) z v‖ := by
      exact (sub_le_iff_le_add).2 htriangle

/-- Hence the frozen residual derivative has positive fixed-base normal Gram
throughout the strengthened closed-grid ball. -/
theorem frozenResidual_fixedBaseNormalGram_pos_on_strengthenedRadius
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (I : Finset (Fin m)) (x z : NSRSAmbient d)
    (hxI : x ∈ normalPivotCell data.forward I)
    (hz : z ∈ ball x (closedGridDerivativeStrengthenedUsableRadius data hC2 x)) :
    0 < normalGramFactor
      ((fderiv ℝ (derivativeRangeResidual data.forward x) z).comp
        (submersionNormalSpace data.forward x).subtypeL) := by
  apply normalGramFactor_pos_of_injective
  intro u v huv
  apply Subtype.ext
  let w : NSRSAmbient d := (u : NSRSAmbient d) - v
  have hw : w ∈ submersionNormalSpace data.forward x := sub_mem u.property v.property
  have hlower := half_cramerScale_mul_norm_le_frozenResidual_fderiv_on_baseNormal
    data hC2 I x z w hxI hw hz
  have hmap : fderiv ℝ (derivativeRangeResidual data.forward x) z w = 0 := by
    dsimp [w]
    rw [map_sub]
    change fderiv ℝ (derivativeRangeResidual data.forward x) z (u : NSRSAmbient d) =
      fderiv ℝ (derivativeRangeResidual data.forward x) z (v : NSRSAmbient d) at huv
    exact sub_eq_zero.mpr huv
  rw [hmap, norm_zero] at hlower
  have hcoef : 0 < gluedPivotDerivativeCramerScale data.forward x / 2 :=
    half_pos (gluedPivotDerivativeCramerScale_pos data.forward x)
  have hwnorm : ‖w‖ = 0 := by
    apply le_antisymm
    · exact (mul_le_mul_iff_of_pos_left hcoef).mp (by simpa using hlower)
    · exact norm_nonneg w
  exact sub_eq_zero.mp (norm_eq_zero.mp hwnorm)

end

end VPSP.N1GenericClosedGridDerivativeOscillation20260925

#print axioms VPSP.N1GenericClosedGridDerivativeOscillation20260925.fderiv_oscillation_le_on_strengthenedRadius
#print axioms VPSP.N1GenericClosedGridDerivativeOscillation20260925.half_cramerScale_mul_norm_le_live_fderiv_on_baseNormal
#print axioms VPSP.N1GenericClosedGridDerivativeOscillation20260925.half_cramerScale_mul_norm_le_frozenResidual_fderiv_on_baseNormal
#print axioms VPSP.N1GenericClosedGridDerivativeOscillation20260925.frozenResidual_fixedBaseNormalGram_pos_on_strengthenedRadius
