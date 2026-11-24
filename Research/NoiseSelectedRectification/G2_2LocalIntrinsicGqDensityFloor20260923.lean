import Research.NoiseSelectedRectification.P2ConstantRankNormalGramContinuity
import Research.NoiseSelectedRectification.P2NSRSNormalGramBase
import Research.NoiseSelectedRectification.P2NSRSClosedGridTaylor

/-!
# Relative fixed-rank local positive floor for the literal intrinsic `G_q` density

The closed-grid certificate fields are only Borel, so the full displayed
integrand is not asserted continuous.  Its elementary positive `1` summand
nevertheless dominates the continuous Gaussian-over-normal-Gram factor along
a fixed normal-rank locus.  This module extracts the resulting *relative*
local density floor at an explicit literal zero-fibre (stratum) anchor.

The neighbourhood is in the fixed-rank locus.  It is deliberately not an
ambient open neighbourhood, and it does not place the whole neighbourhood in
a canonical allocated slice.  A caller must establish the needed containment
of its Borel slice piece separately.
-/

namespace VPSP.G2_2LocalIntrinsicGqDensityFloor20260923

open Filter Topology Set MeasureTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSClosedGridTaylor VPSP.P2NSRSNormalGramBase
open VPSP.P2NSRSPivotNormalScale VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P2ConstantRankNormalGramContinuity

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- The literal closed-grid integrand dominates its Gaussian-over-Gram
principal term at every point where the normal Gram is positive. -/
theorem gaussian_div_normalGram_le_closedGridDerivedIntrinsicGqIntegrand
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hC2 : ContDiff ℝ 2 data.forward) (z : NSRSAmbient d)
    (hgram : 0 < data.normalGram z) :
    data.gaussianWeight z / data.normalGram z ≤
      closedGridDerivedIntrinsicGqIntegrand q data hC2 z := by
  unfold closedGridDerivedIntrinsicGqIntegrand
  dsimp
  have hfactor : 1 ≤
      1 + (closedGridDerivedUsableRadius data hC2 z)⁻¹ ^ q +
        ((canonicalClosedTaylorRemainder data
          (hasClosedIntegerTaylorCertificates_of_contDiff data hC2) z + 1) /
          gluedPivotDerivativeCramerScale data.forward z) ^ q +
        ((canonicalClosedTaylorRemainder data
          (hasClosedIntegerTaylorCertificates_of_contDiff data hC2) z + 1) /
          gluedPivotDerivativeCramerScale data.forward z ^ 2) ^ q := by
    have hradius : 0 ≤ (closedGridDerivedUsableRadius data hC2 z)⁻¹ ^ q :=
      pow_nonneg (inv_nonneg.mpr (le_of_lt (closedGridDerivedUsableRadius_pos data hC2 z))) _
    have hsigma : 0 < gluedPivotDerivativeCramerScale data.forward z :=
      gluedPivotDerivativeCramerScale_pos data.forward z
    have hK : 0 ≤ canonicalClosedTaylorRemainder data
        (hasClosedIntegerTaylorCertificates_of_contDiff data hC2) z := by
      unfold canonicalClosedTaylorRemainder
      positivity
    have hnum : 0 ≤ canonicalClosedTaylorRemainder data
        (hasClosedIntegerTaylorCertificates_of_contDiff data hC2) z + 1 := by linarith
    have hterm1 : 0 ≤ ((canonicalClosedTaylorRemainder data
        (hasClosedIntegerTaylorCertificates_of_contDiff data hC2) z + 1) /
        gluedPivotDerivativeCramerScale data.forward z) ^ q :=
      pow_nonneg (div_nonneg hnum (le_of_lt hsigma)) _
    have hterm2 : 0 ≤ ((canonicalClosedTaylorRemainder data
        (hasClosedIntegerTaylorCertificates_of_contDiff data hC2) z + 1) /
        gluedPivotDerivativeCramerScale data.forward z ^ 2) ^ q :=
      pow_nonneg (div_nonneg hnum (sq_nonneg _)) _
    linarith
  have hprincipal : 0 ≤ data.gaussianWeight z / data.normalGram z := by
    exact div_nonneg (le_of_lt (by
      unfold NSRSFibreSkeleton.gaussianWeight
      exact Real.exp_pos _)) (le_of_lt hgram)
  exact le_mul_of_one_le_right hprincipal hfactor

/-- At a literal stratum anchor, the continuous principal term supplies a
strictly positive `ENNReal` floor on some neighbourhood *within the fixed
normal-rank locus*.  The full certificate-dependent integrand need not be
continuous for this conclusion. -/
theorem exists_local_rankLocus_ennreal_density_floor_at_stratum_anchor
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (alpha : ι) (x : NSRSAmbient d) (hx : x ∈ data.stratum alpha) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∃ U : Set (NSRSAmbient d),
      U ∈ 𝓝[{z | data.normalRank z = data.normalRank x}] x ∧
      ∀ z ∈ U, c ≤ ENNReal.ofReal
        (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z) := by
  let s : Set (NSRSAmbient d) := {z | data.normalRank z = data.normalRank x}
  let g : NSRSAmbient d → ℝ := fun z => data.gaussianWeight z / data.normalGram z
  have hxrank : x ∈ s := rfl
  have hgramx : 0 < data.normalGram x := normalGram_pos_on_stratum data alpha hx
  have hgaussx : 0 < data.gaussianWeight x := by
    unfold NSRSFibreSkeleton.gaussianWeight
    exact Real.exp_pos _
  have hgx : 0 < g x := div_pos hgaussx hgramx
  have hcontgram : ContinuousWithinAt data.normalGram s x := by
    exact (continuousOn_dataNormalGram_on_rank_locus data hclean (data.normalRank x)) x hxrank
  have hcontg : ContinuousWithinAt g s x := by
    exact (continuous_gaussianWeight data).continuousAt.continuousWithinAt.div hcontgram hgramx.ne'
  have hhalf : g x / 2 < g x := by linarith
  have hevent : ∀ᶠ z in 𝓝[s] x, g x / 2 < g z :=
    (tendsto_order.1 hcontg).1 _ hhalf
  let c : ℝ≥0∞ := ENNReal.ofReal (g x / 2)
  refine ⟨c, ?_, {z | g x / 2 < g z}, hevent, ?_⟩
  · exact ENNReal.ofReal_pos.mpr (by linarith)
  · intro z hz
    apply le_trans (ENNReal.ofReal_le_ofReal (le_of_lt hz))
    exact ENNReal.ofReal_le_ofReal
      (gaussian_div_normalGram_le_closedGridDerivedIntrinsicGqIntegrand
        q data hclean.1 z (by
          rw [normalGram_eq_trueNormalGram data z]
          exact normalGramFactor_submersionNormalRestriction_pos data.forward z))

end
end VPSP.G2_2LocalIntrinsicGqDensityFloor20260923

#print axioms VPSP.G2_2LocalIntrinsicGqDensityFloor20260923.gaussian_div_normalGram_le_closedGridDerivedIntrinsicGqIntegrand
#print axioms VPSP.G2_2LocalIntrinsicGqDensityFloor20260923.exists_local_rankLocus_ennreal_density_floor_at_stratum_anchor
