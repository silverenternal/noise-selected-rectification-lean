import Research.NoiseSelectedRectification.N1N2RawTubeCemeteryEnergyGate20260926
import Research.NoiseSelectedRectification.P2NSRSEuclideanLocalGaussianCOV

/-!
# A same-domain physical COV for the N1 raw-tube cemetery

The cemetery is first rescaled into the actual product-coordinate source of
the Euclidean inverse. The COV theorem then applies to precisely its physical
image, conditional on the source being measurable and lying in the local IFT
chart with the usual regularity. No raw normal Lebesgue/Hausdorff identity or
countable overlap bound follows from this local ambient-volume formula.
-/

namespace VPSP.N1N2RawTubeCemeteryPhysicalCOV20260926

open MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P2NSRSEuclideanLocalGaussianCOV
open VPSP.P2FullRectangleRescaledDCT
open VPSP.N1CertifiedRadiusAnchoredAllocation20260925
open VPSP.N1N2CertifiedNormalTubeIncidence20260926
open VPSP.N1N2RawTubeCemeteryEnergyGate20260926

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]
  (data : NSRSFibreSkeleton d m ι)
  (hclean : HasCleanStratumCompatibility data)
  (howner : HasLocalStratumOwnership data)
  (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
  (hne : data.zeroFibre.Nonempty)
  (A : CertifiedRadiusAnchoredSliceAllocation data hclean)

/-- The active N1 domain is Borel from the anchored tangent-cell certificate;
normal rescaling is continuous even at zero noise. -/
theorem measurableSet_rawTubeDomain (i : ℕ) (epsilon : ℝ) :
    MeasurableSet (rawTubeDomain data hclean A i epsilon) := by
  let x : NSRSAmbient d := A.anchored.center i
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  have hnormal : Continuous (normalAffine p0.fst epsilon :
      P2ActualFullRectangleDCT.RawCoordinate data x →
        P2ActualFullRectangleDCT.RawCoordinate data x) := by
    change Continuous (fun p : P2ActualFullRectangleDCT.RawCoordinate data x =>
      (p0.fst + epsilon • p.1, p.2))
    exact (continuous_const.add (continuous_fst.const_smul epsilon)).prodMk continuous_snd
  have hrect : MeasurableSet
      (Metric.closedBall p0.fst (A.radius i) ×ˢ A.anchored.tangentCell i) :=
    Metric.isClosed_closedBall.measurableSet.prod (A.anchored.tangent_measurable i)
  exact hrect.preimage hnormal.measurable

/-- On a raw domain where the actual inverse map is continuous, the
cemetery is Borel because the promoted physical region is Borel. -/
theorem measurableSet_rawTubeCemetery_of_continuousOn
    (i : ℕ) (epsilon : ℝ)
    (hcont : ContinuousOn (rawNormalPhysicalPoint data hclean A i epsilon)
      (rawTubeDomain data hclean A i epsilon)) :
    MeasurableSet (rawTubeCemetery data hclean howner hnonescape hne A i epsilon) := by
  let D := rawTubeDomain data hclean A i epsilon
  let f := rawNormalPhysicalPoint data hclean A i epsilon
  let gap := (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ
  have hD : MeasurableSet D := measurableSet_rawTubeDomain data hclean A i epsilon
  have hgap : MeasurableSet gap :=
    (measurableSet_nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne).compl
  classical
  have hpiece : Measurable (D.piecewise f (fun _ => 0)) :=
    hcont.measurable_piecewise continuous_const.continuousOn hD
  have heq : D ∩ f ⁻¹' gap = D ∩ (D.piecewise f (fun _ => 0)) ⁻¹' gap := by
    ext p
    by_cases hp : p ∈ D <;> simp [hp]
  change MeasurableSet (D ∩ f ⁻¹' gap)
  rw [heq]
  exact hD.inter (hgap.preimage hpiece)

/-- The exact unscaled inverse-coordinate source of the raw cemetery. -/
def cemeteryInverseSource (i : ℕ) (epsilon : ℝ) :
    Set (WithLp 2 (P2ActualFullRectangleDCT.RawCoordinate data
      (A.anchored.center i : NSRSAmbient d))) :=
  let x : NSRSAmbient d := A.anchored.center i
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  (fun p => WithLp.toLp 2 (normalAffine p0.fst epsilon p)) ''
    rawTubeCemetery data hclean howner hnonescape hne A i epsilon

/-- Positive normal rescaling is injective, so Lusin–Souslin sends the
measurable raw cemetery to a measurable inverse-coordinate source. -/
theorem measurableSet_cemeteryInverseSource_of_continuousOn
    (i : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hcont : ContinuousOn (rawNormalPhysicalPoint data hclean A i epsilon)
      (rawTubeDomain data hclean A i epsilon)) :
    MeasurableSet
      (cemeteryInverseSource data hclean howner hnonescape hne A i epsilon) := by
  let x : NSRSAmbient d := A.anchored.center i
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let g : P2ActualFullRectangleDCT.RawCoordinate data x →
      WithLp 2 (P2ActualFullRectangleDCT.RawCoordinate data x) :=
    fun p => WithLp.toLp 2 (normalAffine p0.fst epsilon p)
  have hgcont : Continuous g := by
    apply WithLp.prod_continuous_toLp 2 _ _ |>.comp
    change Continuous (fun p : P2ActualFullRectangleDCT.RawCoordinate data x =>
      (p0.fst + epsilon • p.1, p.2))
    exact (continuous_const.add (continuous_fst.const_smul epsilon)).prodMk continuous_snd
  have hginj : Function.Injective g := by
    intro p q hpq
    have hraw : normalAffine p0.fst epsilon p = normalAffine p0.fst epsilon q :=
      WithLp.toLp_injective 2 hpq
    have hfst : epsilon • p.1 = epsilon • q.1 := by
      simpa [normalAffine] using congrArg Prod.fst hraw
    have hnorm : p.1 = q.1 := by
      have h := congrArg (fun z => epsilon⁻¹ • z) hfst
      simpa [smul_smul, inv_mul_cancel₀ hepsilon.ne'] using h
    exact Prod.ext hnorm (by simpa [normalAffine] using congrArg Prod.snd hraw)
  change MeasurableSet (g '' rawTubeCemetery data hclean howner hnonescape hne A i epsilon)
  exact (measurableSet_rawTubeCemetery_of_continuousOn
    data hclean howner hnonescape hne A i epsilon hcont).image_of_continuousOn_injOn
      hgcont.continuousOn (fun _ _ _ _ h => hginj h)

theorem cemeteryInverseSource_physicalImage (i : ℕ) (epsilon : ℝ) :
    (euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) (A.anchored.center i)) ''
        cemeteryInverseSource data hclean howner hnonescape hne A i epsilon =
    rawNormalPhysicalPoint data hclean A i epsilon ''
      rawTubeCemetery data hclean howner hnonescape hne A i epsilon := by
  ext z
  simp only [cemeteryInverseSource, image_image, rawNormalPhysicalPoint]

theorem cemeteryInverseSource_physicalImage_subset_gap (i : ℕ) (epsilon : ℝ) :
    (euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) (A.anchored.center i)) ''
        cemeteryInverseSource data hclean howner hnonescape hne A i epsilon ⊆
      (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ := by
  rw [cemeteryInverseSource_physicalImage]
  exact rawTubeCemetery_physicalImage_subset_gap
    data hclean howner hnonescape hne A i epsilon

/-- Measurability and exact Gaussian COV on the *actual* cemetery image.
The three local-chart premises identify where the existing Euclidean inverse
is the IFT inverse. In particular the source measurability is explicit. -/
theorem cemetery_physical_measurable_and_gaussianCOV
    {mu : Measure (NSRSAmbient d)}
    (prior : GaussianPriorCompatibility data mu)
    (i : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon)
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
    let C := cemeteryInverseSource data hclean howner hnonescape hne A i epsilon
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) (A.anchored.center i)
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) (A.anchored.center i)
    MeasurableSet (rawNormalPhysicalPoint data hclean A i epsilon ''
      rawTubeCemetery data hclean howner hnonescape hne A i epsilon) ∧
    (∫ z in rawNormalPhysicalPoint data hclean A i epsilon ''
        rawTubeCemetery data hclean howner hnonescape hne A i epsilon,
        residualGaussianLikelihood data epsilon z ∂mu) =
      ∫ w in e ⁻¹' C,
        |(fderiv ℝ (fun v => Xi (e v)) w).det| *
          ((prior.normalizingConstant * data.gaussianWeight (Xi (e w))) *
            residualGaussianLikelihood data epsilon (Xi (e w))) := by
  dsimp only
  have hC : MeasurableSet
      (cemeteryInverseSource data hclean howner hnonescape hne A i epsilon) :=
    measurableSet_cemeteryInverseSource_of_continuousOn
      data hclean howner hnonescape hne A i hepsilon hcont
  have himage : MeasurableSet
      ((euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) (A.anchored.center i)) ''
        cemeteryInverseSource data hclean howner hnonescape hne A i epsilon) :=
    measurableSet_euclideanLocalInverse_image data hclean _ _ hC htarget hagree hc1
  constructor
  · rw [cemeteryInverseSource_physicalImage] at himage
    exact himage
  · rw [← cemeteryInverseSource_physicalImage]
    exact integralOn_euclideanLocalInverse_image_residualGaussianLikelihood_eq_gaussianCOV
      hclean prior _ _ hC htarget hagree hc1 epsilon

/-- A probability prior makes the same local COV integral exponentially
small, with the physical mass of this exact image retained as a factor. -/
theorem cemetery_gaussianCOV_le_gap_mass
    {mu : Measure (NSRSAmbient d)} [IsProbabilityMeasure mu]
    (prior : GaussianPriorCompatibility data mu)
    (i : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon)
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
    let C := cemeteryInverseSource data hclean howner hnonescape hne A i epsilon
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) (A.anchored.center i)
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) (A.anchored.center i)
    (∫ w in e ⁻¹' C,
        |(fderiv ℝ (fun v => Xi (e v)) w).det| *
          ((prior.normalizingConstant * data.gaussianWeight (Xi (e w))) *
            residualGaussianLikelihood data epsilon (Xi (e w)))) ≤
      Real.exp (-(Classical.choose hnonescape ^ 2 / (2 * epsilon ^ 2))) *
        (mu (rawNormalPhysicalPoint data hclean A i epsilon ''
          rawTubeCemetery data hclean howner hnonescape hne A i epsilon)).toReal := by
  dsimp only
  have hbridge := cemetery_physical_measurable_and_gaussianCOV
    data hclean howner hnonescape hne A prior i hepsilon hcont htarget hagree hc1
  rw [← hbridge.2]
  exact setIntegral_residualGaussianLikelihood_le_remainder_gap_mul_measure
    data hclean howner hnonescape hne mu _ hbridge.1
    (rawTubeCemetery_physicalImage_subset_gap
      data hclean howner hnonescape hne A i epsilon) hepsilon

end
end VPSP.N1N2RawTubeCemeteryPhysicalCOV20260926

#print axioms VPSP.N1N2RawTubeCemeteryPhysicalCOV20260926.cemeteryInverseSource_physicalImage
#print axioms VPSP.N1N2RawTubeCemeteryPhysicalCOV20260926.measurableSet_rawTubeDomain
#print axioms VPSP.N1N2RawTubeCemeteryPhysicalCOV20260926.measurableSet_rawTubeCemetery_of_continuousOn
#print axioms VPSP.N1N2RawTubeCemeteryPhysicalCOV20260926.measurableSet_cemeteryInverseSource_of_continuousOn
#print axioms VPSP.N1N2RawTubeCemeteryPhysicalCOV20260926.cemetery_physical_measurable_and_gaussianCOV
#print axioms VPSP.N1N2RawTubeCemeteryPhysicalCOV20260926.cemetery_gaussianCOV_le_gap_mass
