import Research.NoiseSelectedRectification.P2ActualNormalTangentCancellation
import Research.NoiseSelectedRectification.P2ActualWeightedRectangleDCT
import Research.NoiseSelectedRectification.P2RectangleCoefficientFubini

namespace VPSP.P2ActualRectangleTangentCoefficient

open Filter Topology MeasureTheory Set Metric
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2ActualFullRectangleDCT VPSP.P2ActualWeightedRectangleDCT
open VPSP.P2ActualInverseTangentJacobian VPSP.P2ActualNormalTangentCancellation
open VPSP.P2LinearProductRescaling VPSP.P2FullRectangleRescaledDCT
open VPSP.P2RectangleCoefficientFubini

noncomputable section

def actualTangentCoefficient {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data) (prior : GaussianPriorCompatibility data mu)
    (x : NSRSAmbient d) (r : ℝ) (psi : NSRSAmbient d → ℝ) : ℝ :=
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  (2 * Real.pi) ^ ((data.normalRank x : ℝ) / 2) *
    ∫ t in closedBall p0.snd r,
      (normalGramFactor (actualTangentMap data hclean x (p0.fst, t)) /
        data.normalGram (Xi (WithLp.toLp 2 (p0.fst, t)))) *
        (prior.normalizingConstant * data.gaussianWeight (Xi (WithLp.toLp 2 (p0.fst, t)))) *
        psi (Xi (WithLp.toLp 2 (p0.fst, t)))

theorem exists_actualRectangle_tangent_coefficient_le
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    {cap : ℝ} (hcap : 0 < cap) :
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    let haar : ℝ := linearProductHaarFactor (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _))
    ∃ r : ℝ, 0 < r ∧ r ≤ cap ∧ ∀ psi : NSRSAmbient d → ℝ, Continuous psi →
      haar * actualWeightedRectangleLimit hclean prior x r psi =
        actualTangentCoefficient hclean prior x r psi ∧
      Tendsto (fun epsilon : ℝ => haar * ∫ p : RawCoordinate data x,
        rescaledRectangleIntegrand p0.fst r (closedBall p0.snd r)
          (actualRawResidual data hclean x)
          (fun p => actualRawMultiplier hclean prior x p * psi (Xi (WithLp.toLp 2 p))) epsilon p)
        (𝓝[>] (0 : ℝ)) (𝓝 (actualTangentCoefficient hclean prior x r psi)) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
  let haar : ℝ := linearProductHaarFactor (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _))
  obtain ⟨capC, hcapC, hcancel⟩ :=
    exists_owned_closedTangentBall_actual_cancellation data hclean howner prior alpha hx
  obtain ⟨r, hr, hrcap, _hgeom, hall⟩ :=
    exists_actualRectangle_fullNormal_tangent_weighted_integrable_limit_le hclean howner prior alpha hx (lt_min hcap hcapC)
  refine ⟨r, hr, hrcap.trans (min_le_left _ _), ?_⟩
  intro psi hpsi
  obtain ⟨hint, hlimit⟩ := hall psi hpsi
  let H := fun t => actualRawMultiplier hclean prior x (p0.fst, t) *
    psi (Xi (WithLp.toLp 2 (p0.fst, t)))
  let G := fun p : RawCoordinate data x =>
    Real.exp (-‖fderiv ℝ (actualRawResidual data hclean x) (p0.fst, p.2) (p.1, 0)‖ ^ 2 / 2)
  have hfub : actualWeightedRectangleLimit hclean prior x r psi =
      ∫ t in closedBall p0.snd r, H t *
        (∫ u : (fderiv ℝ data.forward x).toLinearMap.range, G (u, t)) := by
    apply integral_tangent_indicator_eq_iterated volume volume _ isClosed_closedBall.measurableSet H G
    simpa only [Measure.volume_eq_prod] using hint
  have heq : haar * actualWeightedRectangleLimit hclean prior x r psi =
      actualTangentCoefficient hclean prior x r psi := by
    rw [hfub]
    change haar * (∫ t in closedBall p0.snd r, H t * (∫ u, G (u, t))) =
      (2 * Real.pi) ^ ((data.normalRank x : ℝ) / 2) * _
    rw [← integral_const_mul, ← integral_const_mul]
    apply setIntegral_congr_fun isClosed_closedBall.measurableSet
    intro t ht
    have htcap := closedBall_subset_closedBall (hrcap.trans (min_le_right _ _)) ht
    have hc := (hcancel t htcap).2.2
    change haar * actualRawMultiplier hclean prior x (p0.fst, t) * (∫ u, G (u, t)) = _ at hc
    change haar * (H t * (∫ u, G (u, t))) = _
    dsimp only [H]
    calc
      _ = (haar * actualRawMultiplier hclean prior x (p0.fst, t) * (∫ u, G (u, t))) *
          psi (Xi (WithLp.toLp 2 (p0.fst, t))) := by ring
      _ = _ := by rw [hc]; ring
  refine ⟨heq, ?_⟩
  simpa only [heq] using hlimit.const_mul haar

theorem exists_actualRectangle_tangent_coefficient
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    let haar : ℝ := linearProductHaarFactor (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _))
    ∃ r : ℝ, 0 < r ∧ ∀ psi : NSRSAmbient d → ℝ, Continuous psi →
      haar * actualWeightedRectangleLimit hclean prior x r psi =
        actualTangentCoefficient hclean prior x r psi ∧
      Tendsto (fun epsilon : ℝ => haar * ∫ p : RawCoordinate data x,
        rescaledRectangleIntegrand p0.fst r (closedBall p0.snd r)
          (actualRawResidual data hclean x)
          (fun p => actualRawMultiplier hclean prior x p * psi (Xi (WithLp.toLp 2 p))) epsilon p)
        (𝓝[>] (0 : ℝ)) (𝓝 (actualTangentCoefficient hclean prior x r psi)) := by
  obtain ⟨r, hr, _, hresult⟩ := exists_actualRectangle_tangent_coefficient_le
    hclean howner prior alpha hx (show (0 : ℝ) < 1 by norm_num)
  exact ⟨r, hr, hresult⟩

end
end VPSP.P2ActualRectangleTangentCoefficient

#print axioms VPSP.P2ActualRectangleTangentCoefficient.exists_actualRectangle_tangent_coefficient

#print axioms VPSP.P2ActualRectangleTangentCoefficient.exists_actualRectangle_tangent_coefficient_le
