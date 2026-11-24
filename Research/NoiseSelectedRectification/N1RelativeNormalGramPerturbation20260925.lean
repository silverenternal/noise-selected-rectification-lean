import Research.NoiseSelectedRectification.N1GenericStrengthenedCoordinateInjectivity20260925

/-!
# Relative normal-Gram perturbation

This module compares two rectangular Jacobians through a common coercive
reference map.  Unlike an absolute operator-norm estimate, the resulting
constant depends only on the domain dimension.  This is the determinant
atom needed to remove powers of the centre derivative norm from the
finite-noise multiplier comparison.
-/

namespace VPSP.N1RelativeNormalGramPerturbation20260925

open VPSP.P1RectangularNormalGram
open VPSP.N1GenericNormalGramQuantitativeComparison20260925
open Set Metric
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1OrthogonalSubmersionProductChart
open VPSP.P1CleanStratumBorelPivotAtlas
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSPivotNormalScale
open VPSP.N1GenericClosedGridDerivativeOscillation20260925
open VPSP.N1GenericStrengthenedCoordinateInjectivity20260925

noncomputable section

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {W : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- A relative pointwise estimate factors through an injective comparison
map and therefore compares rectangular norm determinants without any upper
bound on that comparison map. -/
theorem normalGramFactor_le_pow_mul_of_relative_norm
    (A : U →L[ℝ] V) (B : U →L[ℝ] W) (K c : ℝ)
    (hK : 0 ≤ K) (hc : 0 < c)
    (hBlower : ∀ v, c * ‖v‖ ≤ ‖B v‖)
    (hrelative : ∀ v, ‖A v‖ ≤ K * ‖B v‖) :
    normalGramFactor A ≤
      K ^ Module.finrank ℝ U * normalGramFactor B := by
  have hBinj : Function.Injective B := by
    intro u v huv
    have hzero : B (u - v) = 0 := by simpa using sub_eq_zero.mpr huv
    have hlower := hBlower (u - v)
    rw [hzero, norm_zero] at hlower
    have : ‖u - v‖ = 0 := by nlinarith [norm_nonneg (u - v)]
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  have hclosed : IsClosed (B.range : Set W) :=
    B.range.closed_of_finiteDimensional
  let e : U ≃L[ℝ] B.range := B.equivRange hBinj hclosed
  let G : B.range →L[ℝ] V := A.comp e.symm.toContinuousLinearMap
  have hG : ∀ w, ‖G w‖ ≤ K * ‖w‖ := by
    intro w
    have hw : B (e.symm w) = (w : W) := by
      change ((B.rangeRestrict (e.symm w) : B.range) : W) = (w : W)
      change ((e (e.symm w) : B.range) : W) = (w : W)
      exact congrArg Subtype.val (e.apply_symm_apply w)
    simpa [G, hw] using hrelative (e.symm w)
  have hfactor : A = G.comp B.rangeRestrict := by
    apply ContinuousLinearMap.ext
    intro v
    change A v = A (e.symm (B.rangeRestrict v))
    rw [show B.rangeRestrict v = ⟨B v, B.mem_range_self v⟩ by rfl]
    rw [ContinuousLinearMap.equivRange_symm_apply]
  have hdim : Module.finrank ℝ U = Module.finrank ℝ B.range := by
    exact LinearEquiv.finrank_eq e.toLinearEquiv
  rw [hfactor]
  change (G.toLinearMap.comp B.toLinearMap.rangeRestrict).normDet ≤ _
  rw [LinearMap.normDet_comp_of_finrank_eq B.toLinearMap.rangeRestrict
    G.toLinearMap hdim]
  have hrange : B.toLinearMap.rangeRestrict.normDet = normalGramFactor B := by
    simpa [normalGramFactor] using
      (LinearMap.normDet_codRestrict (f := B.toLinearMap)
        (p := B.toLinearMap.range) (fun v => B.toLinearMap.mem_range_self v))
  rw [hrange]
  change normalGramFactor G * normalGramFactor B ≤ _
  have hGdet : normalGramFactor G ≤ K ^ Module.finrank ℝ B.range :=
    normalGramFactor_le_pow_of_norm_le_mul G K hK hG
  rw [← hdim] at hGdet
  exact mul_le_mul_of_nonneg_right hGdet (normalGramFactor_nonneg B)

/-- If `B` is coercive at scale `c` and `A-B` is at most `c`, then the
Gram factor of `A` is at most `2^dim` times that of `B`. -/
theorem normalGramFactor_le_two_pow_mul_of_sub_norm_le_lower
    (A B : U →L[ℝ] V) (c : ℝ) (hc : 0 < c)
    (hBlower : ∀ v, c * ‖v‖ ≤ ‖B v‖)
    (hsub : ‖A - B‖ ≤ c) :
    normalGramFactor A ≤
      2 ^ Module.finrank ℝ U * normalGramFactor B := by
  apply normalGramFactor_le_pow_mul_of_relative_norm A B 2 c (by norm_num) hc hBlower
  intro v
  calc
    ‖A v‖ ≤ ‖B v‖ + ‖(A - B) v‖ := by
      rw [show A v = (A - B) v + B v by
        simpa only [ContinuousLinearMap.sub_apply] using (sub_add_cancel (A v) (B v)).symm]
      simpa [add_comm] using norm_add_le ((A - B) v) (B v)
    _ ≤ ‖B v‖ + c * ‖v‖ := by
      gcongr
      exact (ContinuousLinearMap.le_opNorm (A - B) v).trans
        (mul_le_mul_of_nonneg_right hsub (norm_nonneg v))
    _ ≤ ‖B v‖ + ‖B v‖ := add_le_add_right (hBlower v) ‖B v‖
    _ = 2 * ‖B v‖ := by ring

/-- Two maps within one quarter of the coercivity scale of the same
reference have relative Gram distortion at most `2^dim`.  The estimate is
independent of the upper operator norm of the reference map. -/
theorem normalGramFactor_le_two_pow_mul_of_common_coercive_reference
    (A B A0 : U →L[ℝ] V) (sigma : ℝ) (hsigma : 0 < sigma)
    (hA0 : ∀ v, sigma * ‖v‖ ≤ ‖A0 v‖)
    (hA : ‖A - A0‖ ≤ sigma / 4)
    (hB : ‖B - A0‖ ≤ sigma / 4) :
    normalGramFactor A ≤
      2 ^ Module.finrank ℝ U * normalGramFactor B := by
  have hBlower : ∀ v, (3 * sigma / 4) * ‖v‖ ≤ ‖B v‖ := by
    intro v
    have hdiff : ‖(B - A0) v‖ ≤ (sigma / 4) * ‖v‖ :=
      (ContinuousLinearMap.le_opNorm (B - A0) v).trans
        (mul_le_mul_of_nonneg_right hB (norm_nonneg v))
    have htri : ‖A0 v‖ ≤ ‖B v‖ + ‖(B - A0) v‖ := by
      rw [show A0 v = (A0 - B) v + B v by
        simpa only [ContinuousLinearMap.sub_apply] using (sub_add_cancel (A0 v) (B v)).symm]
      calc
        ‖(A0 - B) v + B v‖ ≤ ‖(A0 - B) v‖ + ‖B v‖ := norm_add_le _ _
        _ = ‖B v‖ + ‖(B - A0) v‖ := by
          rw [show ‖(A0 - B) v‖ = ‖(B - A0) v‖ by
            simp only [ContinuousLinearMap.sub_apply, norm_sub_rev]]
          ring
    calc
      (3 * sigma / 4) * ‖v‖ = sigma * ‖v‖ - (sigma / 4) * ‖v‖ := by ring
      _ ≤ ‖A0 v‖ - (sigma / 4) * ‖v‖ := sub_le_sub_right (hA0 v) _
      _ ≤ ‖B v‖ := by linarith
  have hAB : ‖A - B‖ ≤ sigma / 2 := by
    calc
      ‖A - B‖ = ‖(A - A0) - (B - A0)‖ := by congr 1 <;> abel
      _ ≤ ‖A - A0‖ + ‖B - A0‖ := norm_sub_le _ _
      _ ≤ sigma / 4 + sigma / 4 := add_le_add hA hB
      _ = sigma / 2 := by ring
  apply normalGramFactor_le_two_pow_mul_of_sub_norm_le_lower A B
    (3 * sigma / 4) (by positivity) hBlower
  exact hAB.trans (by nlinarith)

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- The full product-coordinate differentials at two points of the
strengthened ball differ by at most one Cramer scale.  The tangent block is
fixed and cancels exactly; only the projected forward derivative varies. -/
theorem fullCoordinateDerivative_sub_apply_norm_le_cramerScale_mul
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (x z z0 v : NSRSAmbient d)
    (hz : z ∈ ball x (closedGridDerivativeStrengthenedUsableRadius data hC2 x))
    (hz0 : z0 ∈ ball x (closedGridDerivativeStrengthenedUsableRadius data hC2 x)) :
    let C := fderiv ℝ (euclideanRankSelectedProductCoordinate data.forward
      (hC2.of_le (by norm_num)) x) z
    let C0 := fderiv ℝ (euclideanRankSelectedProductCoordinate data.forward
      (hC2.of_le (by norm_num)) x) z0
    ‖(C0 - C) v‖ ≤ gluedPivotDerivativeCramerScale data.forward x * ‖v‖ := by
  dsimp only
  let P := derivativeRangeProjection (fderiv ℝ data.forward x)
  let B (y : NSRSAmbient d) :=
    fderiv ℝ (derivativeRangeResidual data.forward x) y
  let K := orthogonalKernelCoordinate (B x)
  let C (y : NSRSAmbient d) :=
    fderiv ℝ (euclideanRankSelectedProductCoordinate data.forward
      (hC2.of_le (by norm_num)) x) y
  change ‖(C z0 - C z) v‖ ≤
    gluedPivotDerivativeCramerScale data.forward x * ‖v‖
  have hB (y : NSRSAmbient d) : B y = P.comp (fderiv ℝ data.forward y) := by
    change fderiv ℝ (fun w => P (data.forward w)) y = _
    exact (P.hasFDerivAt.comp y
      ((hC2.of_le (by norm_num)).differentiable one_ne_zero y).hasFDerivAt).fderiv
  have hcomponents (y : NSRSAmbient d) :
      WithLp.ofLp (C y v) = (B y v, K v) := by
    have hformula := fderiv_euclideanRankSelectedProductCoordinate
      data.forward (hC2.of_le (by norm_num)) x y
    rw [show C y = _ by exact hformula]
    rfl
  have hcoord :
      WithLp.ofLp ((C z0 - C z) v) = ((B z0 - B z) v, 0) := by
    rw [sub_apply, WithLp.ofLp_sub, hcomponents, hcomponents]
    simp
  have hnormCoord : ‖(C z0 - C z) v‖ = ‖B z0 v - B z v‖ := by
    have hto := congrArg (WithLp.toLp 2) hcoord
    have heq : (C z0 - C z) v =
        WithLp.toLp 2 ((B z0 - B z) v, 0) := by simpa using hto
    rw [heq, WithLp.norm_toLp_fst]
    rfl
  rw [hnormCoord, hB, hB]
  change ‖P (fderiv ℝ data.forward z0 v) -
      P (fderiv ℝ data.forward z v)‖ ≤ _
  rw [← map_sub]
  calc
    ‖P (fderiv ℝ data.forward z0 v - fderiv ℝ data.forward z v)‖ ≤
        ‖P‖ * ‖fderiv ℝ data.forward z0 v - fderiv ℝ data.forward z v‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖fderiv ℝ data.forward z0 v - fderiv ℝ data.forward z v‖ := by
      gcongr
      exact Submodule.orthogonalProjectionOnto_norm_le
        (fderiv ℝ data.forward x).toLinearMap.range
    _ ≤ gluedPivotDerivativeCramerScale data.forward x * ‖v‖ := by
      rw [one_mul, ← sub_apply]
      have hz' := fderiv_oscillation_le_on_strengthenedRadius data hC2 x z hz
      have hz0' := fderiv_oscillation_le_on_strengthenedRadius data hC2 x z0 hz0
      have hopen :
          ‖fderiv ℝ data.forward z0 - fderiv ℝ data.forward z‖ ≤
            gluedPivotDerivativeCramerScale data.forward x := by
        calc
          ‖fderiv ℝ data.forward z0 - fderiv ℝ data.forward z‖ ≤
              ‖fderiv ℝ data.forward z0 - fderiv ℝ data.forward x‖ +
                ‖fderiv ℝ data.forward z - fderiv ℝ data.forward x‖ := by
            rw [show fderiv ℝ data.forward z0 - fderiv ℝ data.forward z =
              (fderiv ℝ data.forward z0 - fderiv ℝ data.forward x) -
                (fderiv ℝ data.forward z - fderiv ℝ data.forward x) by abel]
            exact norm_sub_le _ _
          _ ≤ gluedPivotDerivativeCramerScale data.forward x := by linarith
      calc
        ‖(fderiv ℝ data.forward z0 - fderiv ℝ data.forward z) v‖ ≤
            ‖fderiv ℝ data.forward z0 - fderiv ℝ data.forward z‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ v
        _ ≤ gluedPivotDerivativeCramerScale data.forward x * ‖v‖ :=
          mul_le_mul_of_nonneg_right hopen (norm_nonneg v)

set_option maxHeartbeats 2000000 in
/-- Literal replacement for the old `M / (sigma/4)` product-coordinate
Gram comparison.  Its constant is `5^ambientDim` and contains no centre
operator norm. -/
theorem fullCoordinateGram_le_five_pow_mul
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (I : Finset (Fin m)) (x z z0 : NSRSAmbient d)
    (hxI : x ∈ normalPivotCell data.forward I)
    (hz : z ∈ ball x (closedGridDerivativeStrengthenedUsableRadius data hC2 x))
    (hz0 : z0 ∈ ball x (closedGridDerivativeStrengthenedUsableRadius data hC2 x)) :
    let C := fderiv ℝ (euclideanRankSelectedProductCoordinate data.forward
      (hC2.of_le (by norm_num)) x) z
    let C0 := fderiv ℝ (euclideanRankSelectedProductCoordinate data.forward
      (hC2.of_le (by norm_num)) x) z0
    normalGramFactor C0 ≤
      5 ^ Module.finrank ℝ (NSRSAmbient d) * normalGramFactor C := by
  dsimp only
  let C := fderiv ℝ (euclideanRankSelectedProductCoordinate data.forward
    (hC2.of_le (by norm_num)) x) z
  let C0 := fderiv ℝ (euclideanRankSelectedProductCoordinate data.forward
    (hC2.of_le (by norm_num)) x) z0
  let sigma := gluedPivotDerivativeCramerScale data.forward x
  apply normalGramFactor_le_pow_mul_of_relative_norm C0 C 5 (sigma / 4)
    (by norm_num) (by exact div_pos (gluedPivotDerivativeCramerScale_pos _ _) (by norm_num))
  · intro v
    exact quarter_cramerScale_mul_norm_le_fullCoordinateDerivative
      data hC2 I x z v hxI hz
  · intro v
    have hdiff := fullCoordinateDerivative_sub_apply_norm_le_cramerScale_mul
      data hC2 x z z0 v hz hz0
    have hlower := quarter_cramerScale_mul_norm_le_fullCoordinateDerivative
      data hC2 I x z v hxI hz
    change sigma / 4 * ‖v‖ ≤ ‖C v‖ at hlower
    change ‖(C0 - C) v‖ ≤ sigma * ‖v‖ at hdiff
    have hfour : sigma * ‖v‖ ≤ 4 * ‖C v‖ := by
      calc
        sigma * ‖v‖ = 4 * (sigma / 4 * ‖v‖) := by ring
        _ ≤ 4 * ‖C v‖ := mul_le_mul_of_nonneg_left hlower (by norm_num)
    calc
      ‖C0 v‖ ≤ ‖C v‖ + ‖(C0 - C) v‖ := by
        simpa only [sub_apply] using norm_le_norm_add_norm_sub' (C0 v) (C v)
      _ ≤ ‖C v‖ + sigma * ‖v‖ := add_le_add_right hdiff _
      _ ≤ ‖C v‖ + 4 * ‖C v‖ := add_le_add_right hfour _
      _ = 5 * ‖C v‖ := by ring

end

end VPSP.N1RelativeNormalGramPerturbation20260925

#print axioms VPSP.N1RelativeNormalGramPerturbation20260925.normalGramFactor_le_pow_mul_of_relative_norm
#print axioms VPSP.N1RelativeNormalGramPerturbation20260925.normalGramFactor_le_two_pow_mul_of_sub_norm_le_lower
#print axioms VPSP.N1RelativeNormalGramPerturbation20260925.normalGramFactor_le_two_pow_mul_of_common_coercive_reference
#print axioms VPSP.N1RelativeNormalGramPerturbation20260925.fullCoordinateDerivative_sub_apply_norm_le_cramerScale_mul
#print axioms VPSP.N1RelativeNormalGramPerturbation20260925.fullCoordinateGram_le_five_pow_mul
