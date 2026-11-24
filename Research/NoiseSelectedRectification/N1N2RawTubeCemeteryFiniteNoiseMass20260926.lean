import Research.NoiseSelectedRectification.N1N2RawTubeCemeteryProductTransport20260926
import Research.NoiseSelectedRectification.N1GenericFiniteNoiseIntegratedCharge20260925

/-! The exact N1 nested finite-noise charge restricted to the raw cemetery. -/

namespace VPSP.N1N2RawTubeCemeteryFiniteNoiseMass20260926

open MeasureTheory Set Metric
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P2FullRectangleRescaledDCT
open VPSP.P2LinearProductRescaling
open VPSP.P2ActualFullRectangleDCT
open VPSP.N1GenericFiniteNoiseIntegratedCharge20260925
open VPSP.N1CertifiedRadiusAnchoredAllocation20260925
open VPSP.N1N2CertifiedNormalTubeIncidence20260926
open VPSP.N1N2RawTubeCemeteryPhysicalCOV20260926
open VPSP.N1N2RawTubeCemeteryProductTransport20260926

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]
  (data : NSRSFibreSkeleton d m ι)
  (hclean : HasCleanStratumCompatibility data)
  (howner : HasLocalStratumOwnership data)
  (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
  (hne : data.zeroFibre.Nonempty)
  (A : CertifiedRadiusAnchoredSliceAllocation data hclean)

/-- The named N1 charge with only raw cemetery normal sections retained. -/
def finiteNoiseCemeteryMass
    {mu : Measure (NSRSAmbient d)} (prior : GaussianPriorCompatibility data mu)
    (stratumDim : ι → ℕ) (alpha : ι) (i : ℕ) (epsilon : ℝ) : ℝ≥0∞ :=
  let x : NSRSAmbient d := A.anchored.center i
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let eRaw := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)
  let B := rawTubeCemetery data hclean howner hnonescape hne A i epsilon
  ∫⁻ t in A.anchored.tangentCell i,
    (∫⁻ u : (fderiv ℝ data.forward x).toLinearMap.range,
      B.indicator (fun p => ENNReal.ofReal
        ((linearProductHaarFactor eRaw : ℝ) *
          ‖rescaledRectangleIntegrand p0.fst (A.radius i)
            (closedBall p0.snd (A.radius i))
            (actualRawResidual data hclean x)
            (actualRawMultiplier hclean prior x) epsilon p‖)) (u, t) ∂volume)
    ∂Measure.euclideanHausdorffMeasure (stratumDim alpha)

/-- Cemetery restriction cannot exceed the existing full N1 cell budget;
this statement uses the identical centre, radius, tangent cell, Haar factor,
and rescaled integrand. -/
theorem finiteNoiseCemeteryMass_le_finiteNoiseCellMass
    {mu : Measure (NSRSAmbient d)} (prior : GaussianPriorCompatibility data mu)
    (stratumDim : ι → ℕ) (alpha : ι) (i : ℕ) (epsilon : ℝ) :
    finiteNoiseCemeteryMass data hclean howner hnonescape hne A prior
      stratumDim alpha i epsilon ≤
    finiteNoiseCellMass hclean prior stratumDim alpha
      (A.anchored.center i : NSRSAmbient d) (A.radius i) epsilon
      (A.anchored.tangentCell i) := by
  unfold finiteNoiseCemeteryMass finiteNoiseCellMass
  dsimp only
  apply lintegral_mono
  intro t
  apply lintegral_mono
  intro u
  by_cases hp : (u, t) ∈ rawTubeCemetery data hclean howner hnonescape hne A i epsilon
  · simp only [Set.indicator_of_mem hp, le_refl]
  · simp only [Set.indicator_of_notMem hp, zero_le]

/-- Tonelli and the real-to-ENNReal conversion identify the exact restricted
N1 nested charge with the raw product set integral. Integrability and
measurability of the restricted live-Jacobian density are explicit; the
bare allocation certificate does not state either property. -/
theorem ofReal_rawCemeteryIntegral_eq_finiteNoiseCemeteryMass
    {mu : Measure (NSRSAmbient d)} (prior : GaussianPriorCompatibility data mu)
    (stratumDim : ι → ℕ) (alpha : ι) (i : ℕ)
    (hdim : stratumDim alpha = Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward
        (A.anchored.center i : NSRSAmbient d))
        (A.anchored.center i : NSRSAmbient d)).toLinearMap.ker)
    (epsilon : ℝ)
    (hcont : ContinuousOn (rawNormalPhysicalPoint data hclean A i epsilon)
      (rawTubeDomain data hclean A i epsilon)) :
    let x : NSRSAmbient d := A.anchored.center i
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    let eRaw := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)
    let B := rawTubeCemetery data hclean howner hnonescape hne A i epsilon
    let f : RawCoordinate data x → ℝ := fun p =>
      (linearProductHaarFactor eRaw : ℝ) *
        ‖rescaledRectangleIntegrand p0.fst (A.radius i)
          (closedBall p0.snd (A.radius i))
          (actualRawResidual data hclean x)
          (actualRawMultiplier hclean prior x) epsilon p‖
    IntegrableOn f B
      ((volume : Measure (fderiv ℝ data.forward x).toLinearMap.range).prod
        (Measure.euclideanHausdorffMeasure (stratumDim alpha))) →
    Measurable (B.indicator (fun p => ENNReal.ofReal (f p))) →
    ENNReal.ofReal (∫ p in B, f p
      ∂((volume : Measure (fderiv ℝ data.forward x).toLinearMap.range).prod
        (Measure.euclideanHausdorffMeasure (stratumDim alpha)))) =
      finiteNoiseCemeteryMass data hclean howner hnonescape hne A prior
        stratumDim alpha i epsilon := by
  dsimp only
  intro hIntegrable hMeas
  let x : NSRSAmbient d := A.anchored.center i
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let eRaw := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)
  let B := rawTubeCemetery data hclean howner hnonescape hne A i epsilon
  let f : RawCoordinate data x → ℝ := fun p =>
    (linearProductHaarFactor eRaw : ℝ) *
      ‖rescaledRectangleIntegrand p0.fst (A.radius i)
        (closedBall p0.snd (A.radius i))
        (actualRawResidual data hclean x)
        (actualRawMultiplier hclean prior x) epsilon p‖
  let W : RawCoordinate data x → ℝ≥0∞ := fun p => ENNReal.ofReal (f p)
  have hB : MeasurableSet B := measurableSet_rawTubeCemetery_of_continuousOn
    data hclean howner hnonescape hne A i epsilon hcont
  have hnonneg : ∀ p, 0 ≤ f p := by
    intro p
    exact mul_nonneg (show 0 ≤ (linearProductHaarFactor eRaw : ℝ) by
      exact_mod_cast (linearProductHaarFactor_pos eRaw).le) (norm_nonneg _)
  have hcell : MeasurableSet (A.anchored.tangentCell i) :=
    A.anchored.tangent_measurable i
  have hreal : ENNReal.ofReal (∫ p in B, f p
      ∂((volume : Measure (fderiv ℝ data.forward x).toLinearMap.range).prod
        (Measure.euclideanHausdorffMeasure (stratumDim alpha)))) =
      ∫⁻ p in B, W p
        ∂((volume : Measure (fderiv ℝ data.forward x).toLinearMap.range).prod
          (Measure.euclideanHausdorffMeasure (stratumDim alpha))) :=
    ofReal_integral_eq_lintegral_ofReal hIntegrable
      (ae_of_all _ hnonneg)
  rw [hreal, ← lintegral_indicator hB]
  rw [hdim, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  rw [lintegral_prod_symm' _ hMeas]
  unfold finiteNoiseCemeteryMass
  dsimp only
  rw [hdim, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  rw [← lintegral_indicator hcell]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ A.anchored.tangentCell i
  · rw [Set.indicator_of_mem ht]
  · rw [Set.indicator_of_notMem ht]
    have hnot : ∀ u : (fderiv ℝ data.forward x).toLinearMap.range,
        (u, t) ∉ B := by
      intro u hu
      exact ht hu.1.2
    have hz : (fun u : (fderiv ℝ data.forward x).toLinearMap.range =>
        B.indicator W (u, t)) = fun _ => 0 := by
      funext u
      exact Set.indicator_of_notMem (hnot u) W
    change (∫⁻ u, B.indicator W (u, t) ∂volume) = 0
    rw [hz]
    exact lintegral_zero

/-- The literal physical cemetery evidence, normalized by the normal noise
power, is charged to the named N1 finite-noise cell mass. This requires
integrability and measurability of the restricted live-Jacobian density in
addition to the local COV chart conditions. -/
theorem ofReal_physicalCemeteryNormalized_le_finiteNoiseCellMass
    {mu : Measure (NSRSAmbient d)} (prior : GaussianPriorCompatibility data mu)
    (stratumDim : ι → ℕ) (alpha : ι) (i : ℕ)
    (hdim : stratumDim alpha = Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward
        (A.anchored.center i : NSRSAmbient d))
        (A.anchored.center i : NSRSAmbient d)).toLinearMap.ker)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hcont : ContinuousOn (rawNormalPhysicalPoint data hclean A i epsilon)
      (rawTubeDomain data hclean A i epsilon))
    (htarget : cemeteryInverseSource data hclean howner hnonescape hne A i epsilon ⊆
      (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) (A.anchored.center i)).target)
    (hagree : ∀ q ∈ cemeteryInverseSource data hclean howner hnonescape hne A i epsilon,
      euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) (A.anchored.center i) q =
      (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) (A.anchored.center i)).symm q)
    (hc1 : ∀ q ∈ cemeteryInverseSource data hclean howner hnonescape hne A i epsilon,
      ContDiffAt ℝ 1
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) (A.anchored.center i)) q) :
    let x : NSRSAmbient d := A.anchored.center i
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    let eRaw := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)
    let B := rawTubeCemetery data hclean howner hnonescape hne A i epsilon
    let f : RawCoordinate data x → ℝ := fun p =>
      (linearProductHaarFactor eRaw : ℝ) *
        ‖rescaledRectangleIntegrand p0.fst (A.radius i)
          (closedBall p0.snd (A.radius i))
          (actualRawResidual data hclean x)
          (actualRawMultiplier hclean prior x) epsilon p‖
    IntegrableOn f B
      ((volume : Measure (fderiv ℝ data.forward x).toLinearMap.range).prod
        (Measure.euclideanHausdorffMeasure (stratumDim alpha))) →
    Measurable (B.indicator (fun p => ENNReal.ofReal (f p))) →
    ENNReal.ofReal
      ((∫ z in rawNormalPhysicalPoint data hclean A i epsilon '' B,
          residualGaussianLikelihood data epsilon z ∂mu) /
        epsilon ^ Module.finrank ℝ (fderiv ℝ data.forward x).toLinearMap.range) ≤
      finiteNoiseCellMass hclean prior stratumDim alpha x (A.radius i) epsilon
        (A.anchored.tangentCell i) := by
  dsimp only
  intro hIntegrable hMeas
  let x : NSRSAmbient d := A.anchored.center i
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let eRaw := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)
  let B := rawTubeCemetery data hclean howner hnonescape hne A i epsilon
  let f : RawCoordinate data x → ℝ := fun p =>
    (linearProductHaarFactor eRaw : ℝ) *
      ‖rescaledRectangleIntegrand p0.fst (A.radius i)
        (closedBall p0.snd (A.radius i))
        (actualRawResidual data hclean x)
        (actualRawMultiplier hclean prior x) epsilon p‖
  have hphysical := cemetery_physicalGaussian_eq_rawHausdorffIntegral
    data hclean howner hnonescape hne A prior stratumDim alpha i hdim
    hepsilon hcont htarget hagree hc1
  dsimp only at hphysical
  have hphysical' :
      (∫ z in rawNormalPhysicalPoint data hclean A i epsilon '' B,
        residualGaussianLikelihood data epsilon z ∂mu) /
          epsilon ^ Module.finrank ℝ (fderiv ℝ data.forward x).toLinearMap.range =
        ∫ p in B, f p
          ∂((volume : Measure (fderiv ℝ data.forward x).toLinearMap.range).prod
            (Measure.euclideanHausdorffMeasure (stratumDim alpha))) := by
    rw [hphysical]
    rw [← integral_const_mul]
  rw [hphysical']
  exact (ofReal_rawCemeteryIntegral_eq_finiteNoiseCemeteryMass
    data hclean howner hnonescape hne A prior stratumDim alpha i hdim
    epsilon hcont hIntegrable hMeas).le.trans
      (finiteNoiseCemeteryMass_le_finiteNoiseCellMass
        data hclean howner hnonescape hne A prior stratumDim alpha i epsilon)

end
end VPSP.N1N2RawTubeCemeteryFiniteNoiseMass20260926

#print axioms VPSP.N1N2RawTubeCemeteryFiniteNoiseMass20260926.finiteNoiseCemeteryMass_le_finiteNoiseCellMass
#print axioms VPSP.N1N2RawTubeCemeteryFiniteNoiseMass20260926.ofReal_rawCemeteryIntegral_eq_finiteNoiseCemeteryMass
#print axioms VPSP.N1N2RawTubeCemeteryFiniteNoiseMass20260926.ofReal_physicalCemeteryNormalized_le_finiteNoiseCellMass
