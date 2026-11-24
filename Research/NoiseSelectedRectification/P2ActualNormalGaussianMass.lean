import Research.NoiseSelectedRectification.P2ActualResidualNormalGram
import Research.NoiseSelectedRectification.P2LinearNormalGaussianMass

namespace VPSP.P2ActualNormalGaussianMass

open MeasureTheory Metric
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2ActualFullRectangleDCT VPSP.P2ActualResidualNormalGram
open VPSP.P2LinearNormalGaussianMass

noncomputable section

/-- The full raw normal Gaussian is evaluated using the actual F-derived
normal derivative; all geometric and nondegeneracy certificates are derived. -/
theorem exists_owned_tangentBall_actualNormalGaussian_mass
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ closedBall p0.snd r,
      let z := Xi (WithLp.toLp 2 (p0.fst, t))
      z ∈ data.stratum alpha ∧
      Integrable (fun u : (fderiv ℝ data.forward x).toLinearMap.range =>
        Real.exp (-‖fderiv ℝ (actualRawResidual data hclean x) (p0.fst, t) (u, 0)‖ ^ 2 / 2)) ∧
      (∫ u : (fderiv ℝ data.forward x).toLinearMap.range,
        Real.exp (-‖fderiv ℝ (actualRawResidual data hclean x) (p0.fst, t) (u, 0)‖ ^ 2 / 2)) =
        (2 * Real.pi) ^ ((data.normalRank x : ℝ) / 2) *
          normalGramFactor (canonicalNormalRestriction
            (fderiv ℝ (derivativeRangeResidual data.forward x) z)) / data.normalGram z := by
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  obtain ⟨r0, hr0, hgram⟩ :=
    exists_owned_zeroSlice_actualNormalMap_gram data hclean x howner alpha hx
  refine ⟨r0 / 2, half_pos hr0, ?_⟩
  intro t ht
  let p : RawCoordinate data x := (p0.fst, t)
  let z := Xi (WithLp.toLp 2 p)
  have hdist : dist (WithLp.toLp 2 p) p0 = dist t p0.snd := by
    have heq : WithLp.toLp 2 p - p0 = WithLp.toLp 2 (0, t - p0.snd) := by
      apply WithLp.ofLp_injective
      ext <;> simp [p]
    rw [dist_eq_norm, heq, WithLp.norm_toLp_snd, dist_eq_norm]
  have hp : WithLp.toLp 2 p ∈ ball p0 r0 := by
    rw [mem_ball, hdist]
    exact (mem_closedBall.mp ht).trans_lt (half_lt_self hr0)
  obtain ⟨howned, hfactor⟩ := hgram p hp rfl
  let A := actualNormalMap data hclean x p
  let B := fderiv ℝ (derivativeRangeResidual data.forward x) z
  have hJB : 0 < normalGramFactor (canonicalNormalRestriction B) :=
    normalGramFactor_pos_of_injective _ (canonicalNormalRestriction_injective B)
  have hJF : 0 < data.normalGram z := by
    rw [normalGram_eq_trueNormalGram]
    exact normalGramFactor_pos_of_injective _
      (canonicalNormalRestriction_injective (fderiv ℝ data.forward z))
  have hApos : 0 < A.toLinearMap.normDet := by
    rw [hfactor]
    exact div_pos hJF hJB
  have hAinj : Function.Injective A :=
    (A.toLinearMap.normDet_ne_zero_tfae.out 0 4).mp hApos.ne'
  refine ⟨howned, integrable_gaussian_injective A hAinj, ?_⟩
  have heval := integral_gaussian_injective A hAinj
  change (∫ u, Real.exp (-‖A u‖ ^ 2 / 2)) = _
  rw [heval]
  change (2 * Real.pi) ^ ((data.normalRank x : ℝ) / 2) / A.toLinearMap.normDet = _
  rw [hfactor]
  exact div_div_eq_mul_div _ _ _

end
end VPSP.P2ActualNormalGaussianMass

#print axioms VPSP.P2ActualNormalGaussianMass.exists_owned_tangentBall_actualNormalGaussian_mass
