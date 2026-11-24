import Research.NoiseSelectedRectification.N1GenericClosedGridDerivativeOscillation20260925

/-!
# Quantitative normal-Gram comparison from singular-value bounds

This file supplies the determinant middleware needed after the derived
closed-grid derivative modulus.  A uniform lower bound on a linear map is
converted into a dimension-aware lower bound for its rectangular
`normDet`; the dual upper bound and their ratio give a literal comparison
for the live and frozen derivatives restricted to the same base normal
space.
-/

namespace VPSP.N1GenericNormalGramQuantitativeComparison20260925

open scoped BigOperators
open Set Metric
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1RectangularNormalGram
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P1CleanStratumBorelPivotAtlas
open VPSP.P2NSRSPivotNormalScale
open VPSP.N1GenericClosedGridDerivativeOscillation20260925

noncomputable section

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A pointwise lower operator bound controls every singular value. -/
theorem singularValues_ge_of_mul_norm_le (A : U →L[ℝ] V) (c : ℝ)
    (hc : 0 ≤ c) (h : ∀ v, c * ‖v‖ ≤ ‖A v‖) {i : ℕ}
    (hi : i < Module.finrank ℝ U) :
    c ≤ A.toLinearMap.singularValues i := by
  let s := A.toLinearMap.singularValues i
  have heig := A.toLinearMap.hasEigenvalue_adjoint_comp_self_sq_singularValues hi
  obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
  have hv0 : v ≠ 0 := hv.2
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have heq : ‖A v‖ ^ 2 = s ^ 2 * ‖v‖ ^ 2 := by
    calc
      ‖A v‖ ^ 2 = inner ℝ (A v) (A v) := (real_inner_self_eq_norm_sq _).symm
      _ = inner ℝ v (A.adjoint (A v)) := (A.adjoint_inner_right v (A v)).symm
      _ = inner ℝ v ((A.adjoint ∘L A) v) := rfl
      _ = inner ℝ v ((s ^ 2) • v) := by
        congr 1
        change (A.adjoint.toLinearMap ∘ₗ A.toLinearMap) v = _
        simpa [s, ContinuousLinearMap.adjoint_toLinearMap] using hv.apply_eq_smul
      _ = s ^ 2 * inner ℝ v v := by rw [inner_smul_right]
      _ = s ^ 2 * ‖v‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]
  have hnonneg : 0 ≤ c * ‖v‖ := mul_nonneg hc (norm_nonneg _)
  have hsquare : (c * ‖v‖) ^ 2 ≤ ‖A v‖ ^ 2 :=
    (sq_le_sq₀ hnonneg (norm_nonneg _)).2 (h v)
  rw [heq] at hsquare
  have hcv : c ^ 2 * ‖v‖ ^ 2 ≤ s ^ 2 * ‖v‖ ^ 2 := by
    simpa [mul_pow] using hsquare
  have hcsq : c ^ 2 ≤ s ^ 2 := by
    exact (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hnorm)).mp hcv
  have hsnonneg : 0 ≤ s := A.toLinearMap.singularValues_nonneg i
  nlinarith

/-- A lower operator bound gives the expected `c ^ dim` rectangular
determinant bound. -/
theorem normalGramFactor_ge_pow_of_mul_norm_le (A : U →L[ℝ] V) (c : ℝ)
    (hc : 0 ≤ c) (h : ∀ v, c * ‖v‖ ≤ ‖A v‖) :
    c ^ Module.finrank ℝ U ≤ normalGramFactor A := by
  rw [normalGramFactor_eq_prod_singularValues]
  calc
    c ^ Module.finrank ℝ U =
        ∏ _i ∈ Finset.range (Module.finrank ℝ U), c := by simp
    _ ≤ _ := by
      apply Finset.prod_le_prod
      · intro i hi
        exact hc
      · intro i hi
        exact singularValues_ge_of_mul_norm_le A c hc h (Finset.mem_range.mp hi)

/-- A pointwise upper operator bound controls every singular value. -/
theorem singularValues_le_of_norm_le_mul (A : U →L[ℝ] V) (C : ℝ)
    (hC : 0 ≤ C) (h : ∀ v, ‖A v‖ ≤ C * ‖v‖) {i : ℕ}
    (hi : i < Module.finrank ℝ U) :
    A.toLinearMap.singularValues i ≤ C := by
  let s := A.toLinearMap.singularValues i
  have heig := A.toLinearMap.hasEigenvalue_adjoint_comp_self_sq_singularValues hi
  obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
  have hv0 : v ≠ 0 := hv.2
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have heq : ‖A v‖ ^ 2 = s ^ 2 * ‖v‖ ^ 2 := by
    calc
      ‖A v‖ ^ 2 = inner ℝ (A v) (A v) := (real_inner_self_eq_norm_sq _).symm
      _ = inner ℝ v (A.adjoint (A v)) := (A.adjoint_inner_right v (A v)).symm
      _ = inner ℝ v ((A.adjoint ∘L A) v) := rfl
      _ = inner ℝ v ((s ^ 2) • v) := by
        congr 1
        change (A.adjoint.toLinearMap ∘ₗ A.toLinearMap) v = _
        simpa [s, ContinuousLinearMap.adjoint_toLinearMap] using hv.apply_eq_smul
      _ = s ^ 2 * inner ℝ v v := by rw [inner_smul_right]
      _ = s ^ 2 * ‖v‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]
  have hupper : 0 ≤ C * ‖v‖ := mul_nonneg hC (norm_nonneg _)
  have hsquare : ‖A v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hupper).2 (h v)
  rw [heq] at hsquare
  have hcv : s ^ 2 * ‖v‖ ^ 2 ≤ C ^ 2 * ‖v‖ ^ 2 := by
    simpa [mul_pow] using hsquare
  have hscsq : s ^ 2 ≤ C ^ 2 := by
    exact (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hnorm)).mp hcv
  have hsnonneg : 0 ≤ s := A.toLinearMap.singularValues_nonneg i
  nlinarith

/-- An upper operator bound gives the dual `C ^ dim` determinant bound. -/
theorem normalGramFactor_le_pow_of_norm_le_mul (A : U →L[ℝ] V) (C : ℝ)
    (hC : 0 ≤ C) (h : ∀ v, ‖A v‖ ≤ C * ‖v‖) :
    normalGramFactor A ≤ C ^ Module.finrank ℝ U := by
  rw [normalGramFactor_eq_prod_singularValues]
  calc
    (∏ i ∈ Finset.range (Module.finrank ℝ U),
        A.toLinearMap.singularValues i) ≤
        ∏ _i ∈ Finset.range (Module.finrank ℝ U), C := by
      apply Finset.prod_le_prod
      · intro i hi
        exact A.toLinearMap.singularValues_nonneg i
      · intro i hi
        exact singularValues_le_of_norm_le_mul A C hC h (Finset.mem_range.mp hi)
    _ = C ^ Module.finrank ℝ U := by simp

theorem normalGramFactor_le_pow_opNorm (A : U →L[ℝ] V) :
    normalGramFactor A ≤ ‖A‖ ^ Module.finrank ℝ U := by
  apply normalGramFactor_le_pow_of_norm_le_mul A ‖A‖ (norm_nonneg _)
  exact fun v => ContinuousLinearMap.le_opNorm A v

/-- Dimension-aware comparison for two maps on the identical domain. -/
theorem normalGramFactor_ratio_comparison
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]
    (A : U →L[ℝ] V) (B : U →L[ℝ] W) (c C : ℝ)
    (hc : 0 < c) (hC : 0 ≤ C)
    (hBlower : ∀ v, c * ‖v‖ ≤ ‖B v‖)
    (hAupper : ∀ v, ‖A v‖ ≤ C * ‖v‖) :
    normalGramFactor A ≤
      (C / c) ^ Module.finrank ℝ U * normalGramFactor B := by
  let n := Module.finrank ℝ U
  have hB := normalGramFactor_ge_pow_of_mul_norm_le B c hc.le hBlower
  have hA := normalGramFactor_le_pow_of_norm_le_mul A C hC hAupper
  have hcpow : 0 < c ^ n := pow_pos hc n
  have hscaled : c ^ n * normalGramFactor A ≤
      C ^ n * normalGramFactor B := by
    calc
      c ^ n * normalGramFactor A ≤ c ^ n * C ^ n :=
        mul_le_mul_of_nonneg_left hA hcpow.le
      _ = C ^ n * c ^ n := mul_comm _ _
      _ ≤ C ^ n * normalGramFactor B :=
        mul_le_mul_of_nonneg_left hB (pow_nonneg hC _)
  rw [div_pow]
  have hrhs : C ^ n / c ^ n * normalGramFactor B =
      (C ^ n * normalGramFactor B) / c ^ n := by
    field_simp [hcpow.ne']
  rw [hrhs]
  exact (le_div_iff₀' hcpow).2 hscaled

/-- Orthogonally project a chosen domain subspace into the intrinsic normal
space of `B`. -/
def canonicalNormalProjectionFromSubspace
    {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (B : E →L[ℝ] G) (N : Submodule ℝ E) :
    N →L[ℝ] canonicalNormalSpace B :=
  ContinuousLinearMap.codRestrict
    ((canonicalNormalSpace B).starProjection.comp N.subtypeL)
    (canonicalNormalSpace B) (fun v => Submodule.starProjection_apply_mem _ _)

theorem norm_canonicalNormalProjectionFromSubspace_le
    {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (B : E →L[ℝ] G) (N : Submodule ℝ E) (v : N) :
    ‖canonicalNormalProjectionFromSubspace B N v‖ ≤ ‖v‖ := by
  exact (canonicalNormalSpace B).norm_starProjection_apply_le (v : E)

/-- Restriction to any equal-dimensional subspace has no larger volume than
restriction to the canonical normal space. -/
theorem normalGramFactor_restrict_subspace_le_canonical
    {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (B : E →L[ℝ] G) (N : Submodule ℝ E)
    (hdim : Module.finrank ℝ N = Module.finrank ℝ (canonicalNormalSpace B)) :
    normalGramFactor (B.comp N.subtypeL) ≤
      normalGramFactor (canonicalNormalRestriction B) := by
  let Q := canonicalNormalProjectionFromSubspace B N
  have hfactor : B.comp N.subtypeL =
      (canonicalNormalRestriction B).comp Q := by
    apply ContinuousLinearMap.ext
    intro v
    change B (v : E) = B ((canonicalNormalSpace B).starProjection (v : E))
    rw [← sub_eq_zero]
    rw [← map_sub]
    apply B.toLinearMap.mem_ker.mp
    have hrem := (canonicalNormalSpace B).sub_starProjection_mem_orthogonal (v : E)
    simpa [canonicalNormalSpace] using hrem
  rw [hfactor]
  change (((canonicalNormalRestriction B).toLinearMap.comp Q.toLinearMap).normDet) ≤ _
  rw [LinearMap.normDet_comp_of_finrank_eq Q.toLinearMap
    (canonicalNormalRestriction B).toLinearMap hdim]
  have hQ : normalGramFactor Q ≤ 1 := by
    simpa using normalGramFactor_le_pow_of_norm_le_mul Q 1 zero_le_one
      (fun v => by
        simpa [Q] using norm_canonicalNormalProjectionFromSubspace_le B N v)
  have hcanonical : 0 ≤ normalGramFactor (canonicalNormalRestriction B) :=
    normalGramFactor_nonneg _
  change normalGramFactor (canonicalNormalRestriction B) * normalGramFactor Q ≤ _
  nlinarith

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- The derivative-oscillation certificate yields a fully explicit lower
bound for the frozen derivative restricted to the literal base normal
space. -/
theorem half_cramerScale_pow_le_frozenResidual_fixedBaseNormalGram
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (I : Finset (Fin m)) (x z : NSRSAmbient d)
    (hxI : x ∈ normalPivotCell data.forward I)
    (hz : z ∈ ball x (closedGridDerivativeStrengthenedUsableRadius data hC2 x)) :
    (gluedPivotDerivativeCramerScale data.forward x / 2) ^
        Module.finrank ℝ (submersionNormalSpace data.forward x) ≤
      normalGramFactor
        ((fderiv ℝ (derivativeRangeResidual data.forward x) z).comp
          (submersionNormalSpace data.forward x).subtypeL) := by
  apply normalGramFactor_ge_pow_of_mul_norm_le
  · exact (half_pos (gluedPivotDerivativeCramerScale_pos data.forward x)).le
  · intro v
    exact half_cramerScale_mul_norm_le_frozenResidual_fderiv_on_baseNormal
      data hC2 I x z v hxI v.property hz

/-- The same explicit lower bound holds for the intrinsic moving canonical
normal restriction of the frozen residual.  The proof passes through the
base normal space and the contractive orthogonal projection middleware. -/
theorem half_cramerScale_pow_le_frozenResidual_canonicalNormalGram
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (I : Finset (Fin m)) (x z : NSRSAmbient d)
    (hxI : x ∈ normalPivotCell data.forward I)
    (hz : z ∈ ball x (closedGridDerivativeStrengthenedUsableRadius data hC2 x)) :
    (gluedPivotDerivativeCramerScale data.forward x / 2) ^
        Module.finrank ℝ (submersionNormalSpace data.forward x) ≤
      normalGramFactor (canonicalNormalRestriction
        (fderiv ℝ (derivativeRangeResidual data.forward x) z)) := by
  let N := submersionNormalSpace data.forward x
  let B := fderiv ℝ (derivativeRangeResidual data.forward x) z
  let R := B.comp N.subtypeL
  have hC1 : ContDiff ℝ 1 data.forward := hC2.of_le (by norm_num)
  have hbaseSurj := derivativeRangeResidual_submersion data.forward hC1 x
  have hdimTarget : Module.finrank ℝ N = Module.finrank ℝ
      (fderiv ℝ data.forward x).toLinearMap.range := by
    have hdim := finrank_canonicalNormalSpace_eq_finrank_codomain
      (fderiv ℝ (derivativeRangeResidual data.forward x) x) hbaseSurj
    change Module.finrank ℝ
      (submersionNormalSpace (derivativeRangeResidual data.forward x) x) = _ at hdim
    rw [submersionNormalSpace_derivativeRangeResidual_eq data.forward hC1 x] at hdim
    exact hdim
  have hRinj : Function.Injective R := by
    have hpos := frozenResidual_fixedBaseNormalGram_pos_on_strengthenedRadius
      data hC2 I x z hxI hz
    exact (R.toLinearMap.normDet_ne_zero_tfae.out 0 4).mp (by
      simpa [R, normalGramFactor] using hpos.ne')
  have hRsurj : Function.Surjective R :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := R.toLinearMap) hdimTarget).mp hRinj
  have hBsurj : B.toLinearMap.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    obtain ⟨v, hv⟩ := hRsurj y
    exact ⟨(v : NSRSAmbient d), hv⟩
  have hdimCanonical : Module.finrank ℝ N =
      Module.finrank ℝ (canonicalNormalSpace B) := by
    calc
      Module.finrank ℝ N = Module.finrank ℝ
          (fderiv ℝ data.forward x).toLinearMap.range :=
        hdimTarget
      _ = Module.finrank ℝ (canonicalNormalSpace B) :=
        (finrank_canonicalNormalSpace_eq_finrank_codomain B hBsurj).symm
  exact (half_cramerScale_pow_le_frozenResidual_fixedBaseNormalGram
    data hC2 I x z hxI hz).trans
      (normalGramFactor_restrict_subspace_le_canonical B N hdimCanonical)

/-- On the identical base-normal domain, the live forward Gram is bounded
by the frozen residual Gram with an explicit dimension-aware ratio.  This
is the strongest literal comparison supplied by the current derivative
modulus without identifying the base-normal restriction with the moving
canonical-normal restriction. -/
theorem live_fixedBaseNormalGram_le_ratio_mul_frozenResidual_fixedBaseNormalGram
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (I : Finset (Fin m)) (x z : NSRSAmbient d)
    (hxI : x ∈ normalPivotCell data.forward I)
    (hz : z ∈ ball x (closedGridDerivativeStrengthenedUsableRadius data hC2 x)) :
    let N := submersionNormalSpace data.forward x
    let A := (fderiv ℝ data.forward z).comp N.subtypeL
    let B := (fderiv ℝ (derivativeRangeResidual data.forward x) z).comp N.subtypeL
    normalGramFactor A ≤
      (‖A‖ / (gluedPivotDerivativeCramerScale data.forward x / 2)) ^
          Module.finrank ℝ N * normalGramFactor B := by
  dsimp only
  refine normalGramFactor_ratio_comparison
    ((fderiv ℝ data.forward z).comp
      (submersionNormalSpace data.forward x).subtypeL)
    ((fderiv ℝ (derivativeRangeResidual data.forward x) z).comp
      (submersionNormalSpace data.forward x).subtypeL)
    (gluedPivotDerivativeCramerScale data.forward x / 2)
    ‖(fderiv ℝ data.forward z).comp
      (submersionNormalSpace data.forward x).subtypeL‖ ?_ ?_ ?_ ?_
  · exact half_pos (gluedPivotDerivativeCramerScale_pos data.forward x)
  · positivity
  · intro v
    exact half_cramerScale_mul_norm_le_frozenResidual_fderiv_on_baseNormal
      data hC2 I x z v hxI v.property hz
  · intro v
    exact ContinuousLinearMap.le_opNorm _ v

/-- The determinant middleware closes the exact forward/frozen inequality
required by the finite-noise gate, with a concrete local constant.  Unlike
the fixed-base comparison, the numerator and denominator here are the
literal moving canonical normal factors used by that gate. -/
theorem normalGram_le_explicit_mul_frozenResidual_canonicalNormalGram
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (I : Finset (Fin m)) (x z : NSRSAmbient d)
    (hxI : x ∈ normalPivotCell data.forward I)
    (hz : z ∈ ball x (closedGridDerivativeStrengthenedUsableRadius data hC2 x)) :
    let F := fderiv ℝ data.forward z
    let B := fderiv ℝ (derivativeRangeResidual data.forward x) z
    let c := gluedPivotDerivativeCramerScale data.forward x / 2
    let U := ‖canonicalNormalRestriction F‖ ^
      Module.finrank ℝ (canonicalNormalSpace F)
    data.normalGram z ≤
      (U / c ^ Module.finrank ℝ (submersionNormalSpace data.forward x)) *
        normalGramFactor (canonicalNormalRestriction B) := by
  dsimp only
  let F := fderiv ℝ data.forward z
  let B := fderiv ℝ (derivativeRangeResidual data.forward x) z
  let c := gluedPivotDerivativeCramerScale data.forward x / 2
  let n := Module.finrank ℝ (submersionNormalSpace data.forward x)
  let U := ‖canonicalNormalRestriction F‖ ^
    Module.finrank ℝ (canonicalNormalSpace F)
  have hc : 0 < c := half_pos (gluedPivotDerivativeCramerScale_pos data.forward x)
  have hcpow : 0 < c ^ n := pow_pos hc n
  have hF : data.normalGram z ≤ U := by
    rw [normalGram_eq_trueNormalGram]
    exact normalGramFactor_le_pow_opNorm (canonicalNormalRestriction F)
  have hB : c ^ n ≤ normalGramFactor (canonicalNormalRestriction B) := by
    exact half_cramerScale_pow_le_frozenResidual_canonicalNormalGram
      data hC2 I x z hxI hz
  have hU : 0 ≤ U := by
    dsimp [U]
    positivity
  have hscaled : c ^ n * data.normalGram z ≤
      U * normalGramFactor (canonicalNormalRestriction B) := by
    calc
      c ^ n * data.normalGram z ≤ c ^ n * U :=
        mul_le_mul_of_nonneg_left hF hcpow.le
      _ = U * c ^ n := mul_comm _ _
      _ ≤ U * normalGramFactor (canonicalNormalRestriction B) :=
        mul_le_mul_of_nonneg_left hB hU
  have hrhs : U / c ^ n * normalGramFactor (canonicalNormalRestriction B) =
      (U * normalGramFactor (canonicalNormalRestriction B)) / c ^ n := by
    field_simp [hcpow.ne']
  rw [hrhs]
  exact (le_div_iff₀' hcpow).2 hscaled

end

end VPSP.N1GenericNormalGramQuantitativeComparison20260925

#print axioms VPSP.N1GenericNormalGramQuantitativeComparison20260925.normalGramFactor_ge_pow_of_mul_norm_le
#print axioms VPSP.N1GenericNormalGramQuantitativeComparison20260925.normalGramFactor_le_pow_opNorm
#print axioms VPSP.N1GenericNormalGramQuantitativeComparison20260925.normalGramFactor_ratio_comparison
#print axioms VPSP.N1GenericNormalGramQuantitativeComparison20260925.half_cramerScale_pow_le_frozenResidual_fixedBaseNormalGram
#print axioms VPSP.N1GenericNormalGramQuantitativeComparison20260925.half_cramerScale_pow_le_frozenResidual_canonicalNormalGram
#print axioms VPSP.N1GenericNormalGramQuantitativeComparison20260925.live_fixedBaseNormalGram_le_ratio_mul_frozenResidual_fixedBaseNormalGram
#print axioms VPSP.N1GenericNormalGramQuantitativeComparison20260925.normalGram_le_explicit_mul_frozenResidual_canonicalNormalGram
