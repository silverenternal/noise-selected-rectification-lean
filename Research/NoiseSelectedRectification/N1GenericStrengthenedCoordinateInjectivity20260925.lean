import Research.NoiseSelectedRectification.N1GenericClosedGridDerivativeOscillation20260925
import Research.NoiseSelectedRectification.P2NSRSEuclideanProductCoordinate
import Research.NoiseSelectedRectification.P2NSRSEuclideanInverseDifferential
import Research.NoiseSelectedRectification.P2LinearProductHaarNormDet
import Research.NoiseSelectedRectification.P2ActualFullRectangleDCT
import Research.NoiseSelectedRectification.N1GenericNormalGramQuantitativeComparison20260925

/-!
# Full product-coordinate injectivity on the derivative-strengthened ball

The derivative modulus was first used only on the frozen normal block.  This
file records the corresponding full-coordinate consequence: the fixed
orthogonal tangent coordinate and the live frozen-residual derivative remain
jointly injective.  This is the exact nonsingularity input needed to compare
the determinant of the actual local inverse at an off-zero normal point with
the determinant on the zero-normal slice.
-/

namespace VPSP.N1GenericStrengthenedCoordinateInjectivity20260925

open Set Metric
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1OrthogonalSubmersionProductChart
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1RectangularNormalGram
open VPSP.P1CleanStratumBorelPivotAtlas
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSEuclideanInverseDifferential
open VPSP.P2NSRSPivotNormalScale
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2LinearProductRescaling
open VPSP.P2LinearProductHaarNormDet
open VPSP.P2ActualFullRectangleDCT
open VPSP.N1GenericClosedGridDerivativeOscillation20260925
open VPSP.N1GenericNormalGramQuantitativeComparison20260925

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- The glued Cramer scale is normalized to be at most one.  This seemingly
small fact is useful when the normal and tangent lower scales are combined. -/
theorem gluedPivotDerivativeCramerScale_le_one
    (f : NSRSAmbient d → NSRSAmbient m) (x : NSRSAmbient d) :
    gluedPivotDerivativeCramerScale f x ≤ 1 := by
  unfold gluedPivotDerivativeCramerScale
  rw [inv_le_one₀]
  · linarith [gluedPivotDerivativeLeftInverseEntryMass_nonneg f x]
  · linarith [gluedPivotDerivativeLeftInverseEntryMass_nonneg f x]

/-- On the strengthened ball the derivative of the *full* Euclidean product
coordinate is injective.  No local-inverse regularity is assumed here: this
is a direct consequence of the live normal lower bound and the fixed
orthogonal tangent projection. -/
theorem fderiv_euclideanRankSelectedProductCoordinate_injective_on_strengthenedRadius
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (I : Finset (Fin m)) (x z : NSRSAmbient d)
    (hxI : x ∈ normalPivotCell data.forward I)
    (hz : z ∈ ball x (closedGridDerivativeStrengthenedUsableRadius data hC2 x)) :
    Function.Injective
      (fderiv ℝ (euclideanRankSelectedProductCoordinate data.forward
        (hC2.of_le (by norm_num)) x) z) := by
  intro u v huv
  let Bx := fderiv ℝ (derivativeRangeResidual data.forward x) x
  let Bz := fderiv ℝ (derivativeRangeResidual data.forward x) z
  let K := orthogonalKernelCoordinate Bx
  let transport :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      ((fderiv ℝ data.forward x).toLinearMap.range)
      (Bx.toLinearMap.ker)).symm
  let w : NSRSAmbient d := u - v
  have hwcoord :
      fderiv ℝ (euclideanRankSelectedProductCoordinate data.forward
        (hC2.of_le (by norm_num)) x) z w = 0 := by
    dsimp [w]
    rw [map_sub, huv, sub_self]
  have hpair : (Bz.prod K) w = 0 := by
    have hformula := fderiv_euclideanRankSelectedProductCoordinate
      data.forward (hC2.of_le (by norm_num)) x z
    rw [hformula] at hwcoord
    apply transport.injective
    simpa [transport, Bx, Bz, K] using hwcoord
  have hKw : K w = 0 := congrArg Prod.snd hpair
  have hwNormalResidual : w ∈ canonicalNormalSpace Bx := by
    rw [← ker_orthogonalKernelCoordinate Bx]
    exact hKw
  have hwNormal : w ∈ submersionNormalSpace data.forward x := by
    change w ∈ submersionNormalSpace (derivativeRangeResidual data.forward x) x at hwNormalResidual
    rw [submersionNormalSpace_derivativeRangeResidual_eq
      data.forward (hC2.of_le (by norm_num)) x] at hwNormalResidual
    exact hwNormalResidual
  have hBw : Bz w = 0 := congrArg Prod.fst hpair
  have hlower :=
    half_cramerScale_mul_norm_le_frozenResidual_fderiv_on_baseNormal
      data hC2 I x z w hxI hwNormal hz
  rw [show fderiv ℝ (derivativeRangeResidual data.forward x) z w = 0 by exact hBw,
    norm_zero] at hlower
  have hcoef : 0 < gluedPivotDerivativeCramerScale data.forward x / 2 :=
    half_pos (gluedPivotDerivativeCramerScale_pos data.forward x)
  have hwnorm : ‖w‖ = 0 := by
    apply le_antisymm
    · exact (mul_le_mul_iff_of_pos_left hcoef).mp (by simpa using hlower)
    · exact norm_nonneg w
  exact sub_eq_zero.mp (norm_eq_zero.mp hwnorm)

/-- Consequently the full product-coordinate Jacobian has strictly positive
norm determinant throughout the same strengthened ball. -/
theorem normalGramFactor_fderiv_euclideanRankSelectedProductCoordinate_pos
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (I : Finset (Fin m)) (x z : NSRSAmbient d)
    (hxI : x ∈ normalPivotCell data.forward I)
    (hz : z ∈ ball x (closedGridDerivativeStrengthenedUsableRadius data hC2 x)) :
    0 < normalGramFactor
      (fderiv ℝ (euclideanRankSelectedProductCoordinate data.forward
        (hC2.of_le (by norm_num)) x) z) := by
  exact normalGramFactor_pos_of_injective _
    (fderiv_euclideanRankSelectedProductCoordinate_injective_on_strengthenedRadius
      data hC2 I x z hxI hz)

/-- The complete live product-coordinate derivative has an explicit lower
singular scale.  The loss `1/4` absorbs both the live normal-to-tangent shear
and recombination of the fixed orthogonal normal/tangent decomposition. -/
theorem quarter_cramerScale_mul_norm_le_fullCoordinateDerivative
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (I : Finset (Fin m)) (x z v : NSRSAmbient d)
    (hxI : x ∈ normalPivotCell data.forward I)
    (hz : z ∈ ball x (closedGridDerivativeStrengthenedUsableRadius data hC2 x)) :
    gluedPivotDerivativeCramerScale data.forward x / 4 * ‖v‖ ≤
      ‖fderiv ℝ (euclideanRankSelectedProductCoordinate data.forward
        (hC2.of_le (by norm_num)) x) z v‖ := by
  let Bx := fderiv ℝ (derivativeRangeResidual data.forward x) x
  let Bz := fderiv ℝ (derivativeRangeResidual data.forward x) z
  let K := orthogonalKernelCoordinate Bx
  let C := fderiv ℝ (euclideanRankSelectedProductCoordinate data.forward
    (hC2.of_le (by norm_num)) x) z
  let k : NSRSAmbient d := (K v : NSRSAmbient d)
  let n : NSRSAmbient d := v - k
  let sigma := gluedPivotDerivativeCramerScale data.forward x
  have hcomponents : WithLp.ofLp (C v) = (Bz v, K v) := by
    have hformula := fderiv_euclideanRankSelectedProductCoordinate
      data.forward (hC2.of_le (by norm_num)) x z
    change WithLp.ofLp
      (fderiv ℝ (euclideanRankSelectedProductCoordinate data.forward
        (hC2.of_le (by norm_num)) x) z v) = _
    rw [hformula]
    rfl
  have hBzv : ‖Bz v‖ ≤ ‖C v‖ := by
    have hfst := WithLp.norm_fst_le
      ((fderiv ℝ data.forward x).toLinearMap.range) (C v)
    have hfstEq : (C v).fst = Bz v := congrArg Prod.fst hcomponents
    rw [hfstEq] at hfst
    exact hfst
  have hKv : ‖K v‖ ≤ ‖C v‖ := by
    have hsnd := WithLp.norm_snd_le
      ((fderiv ℝ data.forward x).toLinearMap.range) (C v)
    have hsndEq : (C v).snd = K v := congrArg Prod.snd hcomponents
    rw [hsndEq] at hsnd
    exact hsnd
  have hknorm : ‖k‖ ≤ ‖C v‖ := by simpa [k] using hKv
  have hnNormal : n ∈ submersionNormalSpace data.forward x := by
    have hKn : K n = 0 := by
      dsimp [n, k]
      rw [map_sub]
      change K v - K (K v : NSRSAmbient d) = 0
      have hproj : K (K v : NSRSAmbient d) = K v := by
        change Bx.toLinearMap.ker.orthogonalProjectionOnto (K v : NSRSAmbient d) = K v
        exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K v)
      rw [hproj, sub_self]
    have hnResidual : n ∈ canonicalNormalSpace Bx := by
      rw [← ker_orthogonalKernelCoordinate Bx]
      exact hKn
    change n ∈ submersionNormalSpace (derivativeRangeResidual data.forward x) x at hnResidual
    rw [submersionNormalSpace_derivativeRangeResidual_eq
      data.forward (hC2.of_le (by norm_num)) x] at hnResidual
    exact hnResidual
  have hnLower : sigma / 2 * ‖n‖ ≤ ‖Bz n‖ := by
    exact half_cramerScale_mul_norm_le_frozenResidual_fderiv_on_baseNormal
      data hC2 I x z n hxI hnNormal hz
  have hosc := fderiv_oscillation_le_on_strengthenedRadius data hC2 x z hz
  have hBzk : ‖Bz k‖ ≤ sigma / 2 * ‖k‖ := by
    let P := derivativeRangeProjection (fderiv ℝ data.forward x)
    have hB (y : NSRSAmbient d) :
        fderiv ℝ (derivativeRangeResidual data.forward x) y =
          P.comp (fderiv ℝ data.forward y) := by
      change fderiv ℝ (fun w => P (data.forward w)) y = _
      exact (P.hasFDerivAt.comp y
        ((hC2.of_le (by norm_num)).differentiable one_ne_zero y).hasFDerivAt).fderiv
    have hBxk : Bx k = 0 := by
      exact (K v).property
    have hPx : P (fderiv ℝ data.forward x k) = 0 := by
      rw [← ContinuousLinearMap.comp_apply, ← hB x]
      exact hBxk
    rw [show Bz = P.comp (fderiv ℝ data.forward z) by exact hB z]
    change ‖P (fderiv ℝ data.forward z k)‖ ≤ _
    rw [show P (fderiv ℝ data.forward z k) =
      P ((fderiv ℝ data.forward z - fderiv ℝ data.forward x) k) by
        rw [sub_apply, map_sub, hPx, sub_zero]]
    calc
      ‖P ((fderiv ℝ data.forward z - fderiv ℝ data.forward x) k)‖ ≤
          ‖P‖ * ‖(fderiv ℝ data.forward z - fderiv ℝ data.forward x) k‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖(fderiv ℝ data.forward z - fderiv ℝ data.forward x) k‖ := by
        gcongr
        exact Submodule.orthogonalProjectionOnto_norm_le
          (fderiv ℝ data.forward x).toLinearMap.range
      _ ≤ sigma / 2 * ‖k‖ := by
        rw [one_mul]
        exact (ContinuousLinearMap.le_opNorm _ k).trans
          (mul_le_mul_of_nonneg_right hosc (norm_nonneg k))
  have hBzn : ‖Bz n‖ ≤ ‖C v‖ + sigma / 2 * ‖k‖ := by
    have heq : Bz n = Bz v - Bz k := by simp [n]
    rw [heq]
    exact (norm_sub_le _ _).trans (add_le_add hBzv hBzk)
  have hsigmaPos : 0 < sigma := gluedPivotDerivativeCramerScale_pos _ _
  have hsigmaOne : sigma ≤ 1 := gluedPivotDerivativeCramerScale_le_one _ _
  have hvdecomp : ‖v‖ ≤ ‖n‖ + ‖k‖ := by
    have hv : v = n + k := by simp [n]
    rw [hv]
    exact norm_add_le _ _
  have hnonnegC : 0 ≤ ‖C v‖ := norm_nonneg _
  have hnonnegn : 0 ≤ ‖n‖ := norm_nonneg _
  have hnonnegk : 0 ≤ ‖k‖ := norm_nonneg _
  dsimp only [sigma] at hnLower hBzk hBzn hsigmaPos hsigmaOne ⊢
  nlinarith

/-- The same block formula gives an upper scale depending only on the centre
derivative and its registered Cramer scale.  In particular it is uniform in
every point of the strengthened ball. -/
theorem fullCoordinateDerivative_norm_le_baseScale_mul
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (x z v : NSRSAmbient d)
    (hz : z ∈ ball x (closedGridDerivativeStrengthenedUsableRadius data hC2 x)) :
    ‖fderiv ℝ (euclideanRankSelectedProductCoordinate data.forward
        (hC2.of_le (by norm_num)) x) z v‖ ≤
      (‖fderiv ℝ data.forward x‖ +
        gluedPivotDerivativeCramerScale data.forward x / 2 + 1) * ‖v‖ := by
  let Bx := fderiv ℝ (derivativeRangeResidual data.forward x) x
  let Bz := fderiv ℝ (derivativeRangeResidual data.forward x) z
  let K := orthogonalKernelCoordinate Bx
  let C := fderiv ℝ (euclideanRankSelectedProductCoordinate data.forward
    (hC2.of_le (by norm_num)) x) z
  let P := derivativeRangeProjection (fderiv ℝ data.forward x)
  have hcomponents : WithLp.ofLp (C v) = (Bz v, K v) := by
    have hformula := fderiv_euclideanRankSelectedProductCoordinate
      data.forward (hC2.of_le (by norm_num)) x z
    change WithLp.ofLp
      (fderiv ℝ (euclideanRankSelectedProductCoordinate data.forward
        (hC2.of_le (by norm_num)) x) z v) = _
    rw [hformula]
    rfl
  have hfstEq : (C v).fst = Bz v := congrArg Prod.fst hcomponents
  have hsndEq : (C v).snd = K v := congrArg Prod.snd hcomponents
  have hproduct : ‖C v‖ ≤ ‖Bz v‖ + ‖K v‖ := by
    have hsq := WithLp.prod_norm_sq_eq_of_L2 (C v)
    rw [hfstEq, hsndEq] at hsq
    nlinarith [norm_nonneg (C v), norm_nonneg (Bz v), norm_nonneg (K v),
      mul_nonneg (norm_nonneg (Bz v)) (norm_nonneg (K v))]
  have hB (y : NSRSAmbient d) :
      fderiv ℝ (derivativeRangeResidual data.forward x) y =
        P.comp (fderiv ℝ data.forward y) := by
    change fderiv ℝ (fun w => P (data.forward w)) y = _
    exact (P.hasFDerivAt.comp y
      ((hC2.of_le (by norm_num)).differentiable one_ne_zero y).hasFDerivAt).fderiv
  have hBz : ‖Bz v‖ ≤ ‖fderiv ℝ data.forward z v‖ := by
    rw [show Bz = P.comp (fderiv ℝ data.forward z) by exact hB z]
    change ‖P (fderiv ℝ data.forward z v)‖ ≤ _
    calc
      _ ≤ ‖P‖ * ‖fderiv ℝ data.forward z v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖fderiv ℝ data.forward z v‖ := by
        gcongr
        exact Submodule.orthogonalProjectionOnto_norm_le
          (fderiv ℝ data.forward x).toLinearMap.range
      _ = _ := one_mul _
  have hosc := fderiv_oscillation_le_on_strengthenedRadius data hC2 x z hz
  have hlive : ‖fderiv ℝ data.forward z v‖ ≤
      (‖fderiv ℝ data.forward x‖ +
        gluedPivotDerivativeCramerScale data.forward x / 2) * ‖v‖ := by
    calc
      ‖fderiv ℝ data.forward z v‖ =
          ‖(fderiv ℝ data.forward z - fderiv ℝ data.forward x) v +
            fderiv ℝ data.forward x v‖ := by
        congr 1
        simp
      _ ≤ ‖(fderiv ℝ data.forward z - fderiv ℝ data.forward x) v‖ +
          ‖fderiv ℝ data.forward x v‖ := norm_add_le _ _
      _ ≤ (gluedPivotDerivativeCramerScale data.forward x / 2) * ‖v‖ +
          ‖fderiv ℝ data.forward x‖ * ‖v‖ := add_le_add
        ((ContinuousLinearMap.le_opNorm _ v).trans
          (mul_le_mul_of_nonneg_right hosc (norm_nonneg v)))
        (ContinuousLinearMap.le_opNorm _ v)
      _ = (‖fderiv ℝ data.forward x‖ +
          gluedPivotDerivativeCramerScale data.forward x / 2) * ‖v‖ := by ring
  have hK : ‖K v‖ ≤ ‖v‖ := by
    exact Bx.toLinearMap.ker.norm_orthogonalProjectionOnto_apply_le v
  calc
    ‖C v‖ ≤ ‖Bz v‖ + ‖K v‖ := hproduct
    _ ≤ (‖fderiv ℝ data.forward x‖ +
          gluedPivotDerivativeCramerScale data.forward x / 2) * ‖v‖ + ‖v‖ :=
      add_le_add (hBz.trans hlive) hK
    _ = (‖fderiv ℝ data.forward x‖ +
          gluedPivotDerivativeCramerScale data.forward x / 2 + 1) * ‖v‖ := by ring

/-- The requested live forward product-coordinate determinant comparison.
Both points may vary independently in the same strengthened ball, while the
constant depends only on the selected centre and ambient dimension. -/
theorem fullCoordinateGram_le_explicit_ratio_mul
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (I : Finset (Fin m)) (x z z0 : NSRSAmbient d)
    (hxI : x ∈ normalPivotCell data.forward I)
    (hz : z ∈ ball x (closedGridDerivativeStrengthenedUsableRadius data hC2 x))
    (hz0 : z0 ∈ ball x (closedGridDerivativeStrengthenedUsableRadius data hC2 x)) :
    let C := fderiv ℝ (euclideanRankSelectedProductCoordinate data.forward
      (hC2.of_le (by norm_num)) x) z
    let C0 := fderiv ℝ (euclideanRankSelectedProductCoordinate data.forward
      (hC2.of_le (by norm_num)) x) z0
    let sigma := gluedPivotDerivativeCramerScale data.forward x
    let M := ‖fderiv ℝ data.forward x‖ + sigma / 2 + 1
    normalGramFactor C0 ≤
      (M / (sigma / 4)) ^ Module.finrank ℝ (NSRSAmbient d) *
        normalGramFactor C := by
  dsimp only
  apply normalGramFactor_ratio_comparison
    (fderiv ℝ (euclideanRankSelectedProductCoordinate data.forward
      (hC2.of_le (by norm_num)) x) z0)
    (fderiv ℝ (euclideanRankSelectedProductCoordinate data.forward
      (hC2.of_le (by norm_num)) x) z)
    (gluedPivotDerivativeCramerScale data.forward x / 4)
    (‖fderiv ℝ data.forward x‖ +
      gluedPivotDerivativeCramerScale data.forward x / 2 + 1)
  · exact div_pos (gluedPivotDerivativeCramerScale_pos _ _) (by norm_num)
  · have hs := (gluedPivotDerivativeCramerScale_pos data.forward x).le
    linarith [norm_nonneg (fderiv ℝ data.forward x)]
  · intro v
    exact quarter_cramerScale_mul_norm_le_fullCoordinateDerivative
      data hC2 I x z v hxI hz
  · intro v
    exact fullCoordinateDerivative_norm_le_baseScale_mul data hC2 x z0 v hz0

/-- For mutually inverse differentials, the inverse Jacobian is exactly the
reciprocal of the forward Jacobian.  Keeping this as a norm-determinant
identity avoids introducing a second tangent/normal envelope. -/
theorem normalGramFactor_eq_inv_of_comp_eq_id
    {E Q : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
    (C : E →L[ℝ] Q) (D : Q →L[ℝ] E)
    (hrank : Module.finrank ℝ Q = Module.finrank ℝ E)
    (hCD : C.comp D = ContinuousLinearMap.id ℝ Q)
    (hCpos : 0 < normalGramFactor C) :
    normalGramFactor D = (normalGramFactor C)⁻¹ := by
  have hprod := LinearMap.normDet_comp_of_finrank_eq D.toLinearMap C.toLinearMap hrank
  have hone : normalGramFactor C * normalGramFactor D = 1 := by
    change C.toLinearMap.normDet * D.toLinearMap.normDet = 1
    rw [← hprod, show C.toLinearMap.comp D.toLinearMap =
      (ContinuousLinearMap.id ℝ Q).toLinearMap by
        exact congrArg ContinuousLinearMap.toLinearMap hCD]
    exact LinearMap.normDet_id
  apply mul_left_cancel₀ hCpos.ne'
  rw [hone, mul_inv_cancel₀ hCpos.ne']

/-- The actual inverse multiplier, after the fixed Haar normalization, is
exactly the Gaussian density divided by the Jacobian of the live *forward*
product coordinate.  This is the determinant middleware needed for the
same-tangent relative comparison. -/
theorem haarFactor_mul_actualRawMultiplier_eq_forwardCoordinateDensity
    {data : NSRSFibreSkeleton d m ι} {mu : MeasureTheory.Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (I : Finset (Fin m)) (x : NSRSAmbient d)
    (p : RawCoordinate data x)
    (hxI : x ∈ normalPivotCell data.forward I)
    (hq : WithLp.toLp 2 p ∈
      (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).target)
    (hlocal : euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x =ᶠ[nhds (WithLp.toLp 2 p)]
      (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).symm)
    (hc1 : ContDiffAt ℝ 1
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) (WithLp.toLp 2 p))
    (hz : let Xi := (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x)
      Xi (WithLp.toLp 2 p) ∈ ball x
        (closedGridDerivativeStrengthenedUsableRadius data (hclean.1) x)) :
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    let z := Xi (WithLp.toLp 2 p)
    let C := fderiv ℝ (euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x) z
    (linearProductHaarFactor
      (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)) : ℝ) *
        actualRawMultiplier hclean prior x p =
      (normalGramFactor C)⁻¹ *
        (prior.normalizingConstant * data.gaussianWeight z) := by
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let z := Xi (WithLp.toLp 2 p)
  let C := fderiv ℝ (euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x) z
  let D := fderiv ℝ Xi (WithLp.toLp 2 p)
  have hCD : C.comp D = ContinuousLinearMap.id ℝ _ := by
    exact fderiv_euclideanCoordinate_comp_fderiv_localInverse_eq_id
      data hclean x (WithLp.toLp 2 p) hq hlocal hc1
  have hCpos : 0 < normalGramFactor C := by
    exact normalGramFactor_fderiv_euclideanRankSelectedProductCoordinate_pos
      data (hclean.1) I x z hxI hz
  have hrank : Module.finrank ℝ
      (WithLp 2 ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)) =
      Module.finrank ℝ (NSRSAmbient d) := e.toLinearEquiv.finrank_eq.symm
  have hrecip : normalGramFactor D = (normalGramFactor C)⁻¹ :=
    normalGramFactor_eq_inv_of_comp_eq_id C D hrank hCD hCpos
  have hdet := actualInverse_haarFactor_mul_abs_det_eq_normalGram
    data hclean x (WithLp.toLp 2 p) hc1
  dsimp only [actualRawMultiplier]
  change (linearProductHaarFactor
      (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)) : ℝ) *
      (|(fderiv ℝ (fun w => Xi (e w)) (e.symm (WithLp.toLp 2 p))).det| *
        (prior.normalizingConstant * data.gaussianWeight z)) = _
  rw [← mul_assoc, hdet, hrecip]

/-- Exact Gaussian comparison between any two ambient points.  This isolates
the prior factor from the determinant perturbation without a compact
supremum. -/
theorem gaussianWeight_eq_exp_energyDifference_mul
    (data : NSRSFibreSkeleton d m ι) (z z0 : NSRSAmbient d) :
    data.gaussianWeight z =
      Real.exp ((‖z0‖ ^ 2 - ‖z‖ ^ 2) / 2) * data.gaussianWeight z0 := by
  unfold NSRSFibreSkeleton.gaussianWeight
  rw [← Real.exp_add]
  congr 1
  ring

/-- If the zero-normal comparison point lies in a radius-`r` ambient ball,
the Gaussian part of the same-tangent multiplier ratio has the explicit
uniform factor shown below.  The off-zero point needs no extra bound because
its energy enters with the favourable sign. -/
theorem gaussianWeight_le_exp_ballEnergy_mul
    (data : NSRSFibreSkeleton d m ι) (x z z0 : NSRSAmbient d) {r : ℝ}
    (hr : 0 ≤ r) (hz0 : z0 ∈ closedBall x r) :
    data.gaussianWeight z ≤
      Real.exp ((‖x‖ + r) ^ 2 / 2) * data.gaussianWeight z0 := by
  have hnorm : ‖z0‖ ≤ ‖x‖ + r := by
    calc
      ‖z0‖ = ‖(z0 - x) + x‖ := by
        congr 1
        abel
      _ ≤ ‖z0 - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ r + ‖x‖ := by
        gcongr
        simpa [dist_eq_norm] using (mem_closedBall.mp hz0)
      _ = ‖x‖ + r := add_comm _ _
  have henergy : (‖z0‖ ^ 2 - ‖z‖ ^ 2) / 2 ≤ (‖x‖ + r) ^ 2 / 2 := by
    have hxrad : 0 ≤ ‖x‖ + r := add_nonneg (norm_nonneg x) hr
    have hzsq : ‖z0‖ ^ 2 ≤ (‖x‖ + r) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg z0) hxrad).2 hnorm
    nlinarith [sq_nonneg ‖z‖]
  rw [gaussianWeight_eq_exp_energyDifference_mul data z z0]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr henergy)
    (Real.exp_pos _).le


end

end VPSP.N1GenericStrengthenedCoordinateInjectivity20260925

#print axioms VPSP.N1GenericStrengthenedCoordinateInjectivity20260925.gluedPivotDerivativeCramerScale_le_one
#print axioms VPSP.N1GenericStrengthenedCoordinateInjectivity20260925.fderiv_euclideanRankSelectedProductCoordinate_injective_on_strengthenedRadius
#print axioms VPSP.N1GenericStrengthenedCoordinateInjectivity20260925.normalGramFactor_fderiv_euclideanRankSelectedProductCoordinate_pos
#print axioms VPSP.N1GenericStrengthenedCoordinateInjectivity20260925.quarter_cramerScale_mul_norm_le_fullCoordinateDerivative
#print axioms VPSP.N1GenericStrengthenedCoordinateInjectivity20260925.fullCoordinateDerivative_norm_le_baseScale_mul
#print axioms VPSP.N1GenericStrengthenedCoordinateInjectivity20260925.fullCoordinateGram_le_explicit_ratio_mul
#print axioms VPSP.N1GenericStrengthenedCoordinateInjectivity20260925.normalGramFactor_eq_inv_of_comp_eq_id
#print axioms VPSP.N1GenericStrengthenedCoordinateInjectivity20260925.haarFactor_mul_actualRawMultiplier_eq_forwardCoordinateDensity
#print axioms VPSP.N1GenericStrengthenedCoordinateInjectivity20260925.gaussianWeight_eq_exp_energyDifference_mul
#print axioms VPSP.N1GenericStrengthenedCoordinateInjectivity20260925.gaussianWeight_le_exp_ballEnergy_mul
