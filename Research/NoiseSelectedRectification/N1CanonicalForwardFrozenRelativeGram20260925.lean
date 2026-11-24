import Research.NoiseSelectedRectification.N1CanonicalNormalLowerTransfer20260925
import Research.NoiseSelectedRectification.N1RelativeNormalGramPerturbation20260925
import Research.NoiseSelectedRectification.P2NSRSForwardResidualNormalCancellation

/-! # M-free forward/frozen canonical Gram comparison -/
namespace VPSP.N1CanonicalForwardFrozenRelativeGram20260925

set_option maxHeartbeats 3000000

open Set Metric
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1RectangularNormalGram
open VPSP.P1CleanStratumBorelPivotAtlas
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSPivotNormalScale
open VPSP.N1GenericClosedGridDerivativeOscillation20260925
open VPSP.N1GenericNormalGramQuantitativeComparison20260925
open VPSP.N1RelativeNormalGramPerturbation20260925
open VPSP.N1CanonicalNormalLowerTransfer20260925
open VPSP.P2NSRSForwardResidualNormalCancellation

noncomputable section
variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- At equal live rank, the forward canonical Gram is controlled by the
frozen projected-residual canonical Gram with the pure rank constant `3^r`.
No centre derivative norm occurs. -/
theorem normalGram_le_three_pow_mul_frozenResidual_canonicalNormalGram
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (I : Finset (Fin m)) (x z : NSRSAmbient d)
    (hxI : x ∈ normalPivotCell data.forward I)
    (hz : z ∈ ball x (closedGridDerivativeStrengthenedUsableRadius data hC2 x))
    (hrank : data.normalRank z = data.normalRank x) :
    let B := fderiv ℝ (derivativeRangeResidual data.forward x) z
    data.normalGram z ≤
      3 ^ data.normalRank z *
        normalGramFactor (canonicalNormalRestriction B) := by
  let Fx := fderiv ℝ data.forward x
  let F := fderiv ℝ data.forward z
  let P := derivativeRangeProjection Fx
  let B := fderiv ℝ (derivativeRangeResidual data.forward x) z
  let N := submersionNormalSpace data.forward x
  let R := B.comp N.subtypeL
  let sigma := gluedPivotDerivativeCramerScale data.forward x
  have hB : B = P.comp F := by
    change fderiv ℝ (fun w => P (data.forward w)) z = _
    exact (P.hasFDerivAt.comp z
      ((hC2.of_le (by norm_num)).differentiable one_ne_zero z).hasFDerivAt).fderiv
  have hbaseSurj := derivativeRangeResidual_submersion data.forward
    (hC2.of_le (by norm_num)) x
  have hdimTarget : Module.finrank ℝ N = Module.finrank ℝ Fx.toLinearMap.range := by
    have hdim := finrank_canonicalNormalSpace_eq_finrank_codomain
      (fderiv ℝ (derivativeRangeResidual data.forward x) x) hbaseSurj
    change Module.finrank ℝ
      (submersionNormalSpace (derivativeRangeResidual data.forward x) x) = _ at hdim
    rw [submersionNormalSpace_derivativeRangeResidual_eq
      data.forward (hC2.of_le (by norm_num)) x] at hdim
    exact hdim
  have hRlower : ∀ v : N, sigma / 2 * ‖v‖ ≤ ‖R v‖ := by
    intro v
    exact half_cramerScale_mul_norm_le_frozenResidual_fderiv_on_baseNormal
      data hC2 I x z v hxI v.property hz
  have hRinj : Function.Injective R := by
    intro u v huv
    have hl := hRlower (u - v)
    have hzero : R (u - v) = 0 := by simpa using sub_eq_zero.mpr huv
    rw [hzero, norm_zero] at hl
    have hs : 0 < sigma / 2 := half_pos (gluedPivotDerivativeCramerScale_pos _ _)
    have hn : ‖u - v‖ = 0 := by nlinarith [norm_nonneg (u - v)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  have hRsurj : Function.Surjective R :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := R.toLinearMap) hdimTarget).mp hRinj
  have hBsurj : B.toLinearMap.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    obtain ⟨v, hv⟩ := hRsurj y
    exact ⟨(v : NSRSAmbient d), hv⟩
  have hdimCanonicalB : Module.finrank ℝ N =
      Module.finrank ℝ (canonicalNormalSpace B) := by
    exact hdimTarget.trans
      (finrank_canonicalNormalSpace_eq_finrank_codomain B hBsurj).symm
  have hBcanLower : ∀ v : canonicalNormalSpace B,
      sigma / 2 * ‖v‖ ≤ ‖canonicalNormalRestriction B v‖ :=
    canonicalNormalRestriction_lower_of_subspace_lower B N (sigma / 2)
      (half_pos (gluedPivotDerivativeCramerScale_pos _ _)) hdimCanonicalB hRlower
  have hkerle : F.toLinearMap.ker ≤ B.toLinearMap.ker := by
    rw [hB]
    exact LinearMap.ker_le_ker_comp F.toLinearMap P.toLinearMap
  have hrangeB : Module.finrank ℝ B.toLinearMap.range = data.normalRank x := by
    calc
      Module.finrank ℝ B.toLinearMap.range =
          Module.finrank ℝ Fx.toLinearMap.range := by
            rw [hBsurj]
            exact _root_.finrank_top ℝ Fx.toLinearMap.range
      _ = data.normalRank x := rfl
  have hkerdim : Module.finrank ℝ F.toLinearMap.ker =
      Module.finrank ℝ B.toLinearMap.ker := by
    have hFdim := LinearMap.finrank_range_add_finrank_ker F.toLinearMap
    have hBdim := LinearMap.finrank_range_add_finrank_ker B.toLinearMap
    have hFrange : Module.finrank ℝ F.toLinearMap.range = data.normalRank x := by
      change data.normalRank z = data.normalRank x
      exact hrank
    rw [hFrange] at hFdim
    rw [hrangeB] at hBdim
    omega
  have hker : F.toLinearMap.ker = B.toLinearMap.ker :=
    Submodule.eq_of_le_of_finrank_eq hkerle hkerdim
  have hnormal : canonicalNormalSpace F = canonicalNormalSpace B := by
    simp only [canonicalNormalSpace, hker]
  have hnormalRankB : Module.finrank ℝ (canonicalNormalSpace B) =
      data.normalRank z := by
    calc
      Module.finrank ℝ (canonicalNormalSpace B) = Module.finrank ℝ N :=
        hdimCanonicalB.symm
      _ = Module.finrank ℝ Fx.toLinearMap.range := hdimTarget
      _ = data.normalRank x := rfl
      _ = data.normalRank z := hrank.symm
  rw [normalGram_eq_trueNormalGram]
  let Acan : canonicalNormalSpace B →L[ℝ] NSRSAmbient m :=
    forwardOnResidualNormal F B
  let Bcan := canonicalNormalRestriction B
  have hAgram : normalGramFactor Acan =
      normalGramFactor (canonicalNormalRestriction F) := by
    exact normalGramFactor_forwardOnResidualNormal_eq_forward_of_ker_eq
      F B hker.symm
  change normalGramFactor (canonicalNormalRestriction F) ≤
    3 ^ data.normalRank z * normalGramFactor (canonicalNormalRestriction B)
  rw [← hAgram]
  rw [← hnormalRankB]
  apply normalGramFactor_le_pow_mul_of_relative_norm
    Acan Bcan 3 (sigma / 2) (by norm_num)
    (half_pos (gluedPivotDerivativeCramerScale_pos _ _)) hBcanLower
  intro v
  let y : NSRSAmbient m := F (v : NSRSAmbient d)
  have hprojFx (w : NSRSAmbient d) :
      ((P (Fx w) : Fx.toLinearMap.range) : NSRSAmbient m) = Fx w := by
    exact congrArg Subtype.val
      (derivativeRangeProjection_apply_eq_rangeElement_of_mem Fx (Fx w)
        ⟨w, rfl⟩)
  have hB_apply (w : NSRSAmbient d) :
      (B w : Fx.toLinearMap.range) = P (F w) := by
    simpa using congrArg
      (fun T : NSRSAmbient d →L[ℝ] Fx.toLinearMap.range => T w) hB
  have hosc := fderiv_oscillation_le_on_strengthenedRadius data hC2 x z hz
  have hdiff : ‖y - (B (v : NSRSAmbient d) : Fx.toLinearMap.range)‖ ≤
      sigma * ‖v‖ := by
    rw [hB_apply]
    change ‖F (v : NSRSAmbient d) -
      (P (F (v : NSRSAmbient d)) : NSRSAmbient m)‖ ≤ _
    let q := (F - Fx) (v : NSRSAmbient d)
    have heq : F (v : NSRSAmbient d) - (P (F (v : NSRSAmbient d)) : NSRSAmbient m) =
        q - (P q : NSRSAmbient m) := by
      dsimp [q]
      rw [sub_apply, map_sub]
      change F (v : NSRSAmbient d) -
          (P (F (v : NSRSAmbient d)) : NSRSAmbient m) =
        (F (v : NSRSAmbient d) - Fx (v : NSRSAmbient d)) -
          ((P (F (v : NSRSAmbient d)) : NSRSAmbient m) -
            (P (Fx (v : NSRSAmbient d)) : NSRSAmbient m))
      rw [hprojFx]
      abel
    rw [heq]
    calc
      ‖q - (P q : NSRSAmbient m)‖ ≤ ‖q‖ + ‖(P q : Fx.toLinearMap.range)‖ :=
        norm_sub_le _ _
      _ ≤ ‖q‖ + ‖q‖ := by
        gcongr
        calc
          ‖P q‖ ≤ ‖P‖ * ‖q‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * ‖q‖ := by
            gcongr
            exact Submodule.orthogonalProjectionOnto_norm_le Fx.toLinearMap.range
          _ = ‖q‖ := one_mul _
      _ = 2 * ‖q‖ := by ring
      _ ≤ sigma * ‖v‖ := by
        dsimp [q]
        calc
          2 * ‖(F - Fx) (v : NSRSAmbient d)‖ ≤
              2 * (‖F - Fx‖ * ‖(v : canonicalNormalSpace B)‖) := by
                gcongr
                exact ContinuousLinearMap.le_opNorm _ _
          _ ≤ 2 * ((sigma / 2) * ‖v‖) := by gcongr
          _ = sigma * ‖v‖ := by ring
  change ‖F (v : NSRSAmbient d)‖ ≤ 3 * ‖B (v : NSRSAmbient d)‖
  let b : NSRSAmbient m :=
    ((B (v : NSRSAmbient d) : Fx.toLinearMap.range) : NSRSAmbient m)
  calc
    ‖F (v : NSRSAmbient d)‖ ≤
        ‖b‖ + ‖y - b‖ := by
      change ‖y‖ ≤ _
      calc
        ‖y‖ = ‖b + (y - b)‖ := by congr 1 <;> abel
        _ ≤ ‖b‖ + ‖y - b‖ := norm_add_le _ _
    _ ≤ ‖B (v : NSRSAmbient d)‖ + sigma * ‖v‖ := by
      simpa [b] using
        add_le_add_left hdiff ‖B (v : NSRSAmbient d)‖
    _ ≤ ‖B (v : NSRSAmbient d)‖ + 2 * ‖B (v : NSRSAmbient d)‖ := by
      have hlower := hBcanLower v
      change sigma / 2 * ‖v‖ ≤ ‖B (v : NSRSAmbient d)‖ at hlower
      linarith
    _ = 3 * ‖B (v : NSRSAmbient d)‖ := by ring

end
end VPSP.N1CanonicalForwardFrozenRelativeGram20260925

#print axioms VPSP.N1CanonicalForwardFrozenRelativeGram20260925.normalGram_le_three_pow_mul_frozenResidual_canonicalNormalGram
