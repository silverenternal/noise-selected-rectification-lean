import Research.NoiseSelectedRectification.P2NSRSEuclideanInverseCOV
import Research.NoiseSelectedRectification.P2NSRSGaussianPriorCompatibility

/-!
# Gaussian finite-noise COV on one Euclidean NSR-S inverse cell

This is the same-cell bridge between the N1 square change-of-variables node
and N2's actual Gaussian-compatible posterior.  It is deliberately local:
the full nonlinear Jacobian is retained after pullback, and no fixed-level
Hausdorff formula, normal freezing, or countable envelope is asserted.
-/

namespace VPSP.P2NSRSEuclideanLocalGaussianCOV

open MeasureTheory Set
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSEuclideanInverseCOV
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P2NSRSCanonicalComplementSuppression

noncomputable section

/-- The actual Euclidean local inverse has a Borel image on every Borel
cell on which it agrees with the literal IFT inverse.  This is the precise
measurability input required to apply the Gaussian-prior identity to the
same image used by square COV. -/
theorem measurableSet_euclideanLocalInverse_image
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (C : Set (WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)))
    (hC : MeasurableSet C)
    (htarget : C ⊆ (euclideanRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x).target)
    (hagree : ∀ q ∈ C,
      euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x q =
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm q)
    (hc1 : ∀ q ∈ C,
      ContDiffAt ℝ 1
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x) q) :
    MeasurableSet
      ((euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) '' C) := by
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x
  let chart := euclideanRankSelectedProductChart data.forward
    (hclean.1.of_le (by norm_num)) x
  have hXi_inj : Set.InjOn Xi C := by
    intro q hq q' hq' heq
    have hqagree : Xi q = chart.symm q := by
      simpa [Xi, chart] using hagree q hq
    have hq'agree : Xi q' = chart.symm q' := by
      simpa [Xi, chart] using hagree q' hq'
    rw [hqagree, hq'agree] at heq
    exact chart.symm.injOn (htarget hq) (htarget hq') heq
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let phi : NSRSAmbient d → NSRSAmbient d := fun w => Xi (e w)
  let S : Set (NSRSAmbient d) := e ⁻¹' C
  have hS : MeasurableSet S := hC.preimage e.continuous.measurable
  have hphi_derivative : ∀ w ∈ S,
      HasFDerivWithinAt phi (fderiv ℝ phi w) S w := by
    intro w hw
    exact ((hc1 (e w) hw).comp w e.contDiff.contDiffAt).differentiableAt_one
      |>.hasFDerivAt.hasFDerivWithinAt
  have hphi_inj : Set.InjOn phi S := by
    intro w hw w' hw' heq
    apply e.injective
    exact hXi_inj hw hw' heq
  have himage : phi '' S = Xi '' C := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨e w, hw, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      refine ⟨e.symm q, ?_, ?_⟩
      · change e (e.symm q) ∈ C
        simpa using hq
      · simp [phi]
  rw [← himage]
  exact measurable_image_of_fderivWithin hS
    (fun w hw => hphi_derivative w hw) hphi_inj

/-- A compact Euclidean inverse-coordinate cell has a compact physical image.
The continuity hypothesis is the actual local `C¹` regularity already needed
by the square COV theorem; no global inverse extension or second chart is
introduced.  This is the compactness input that makes fixed-noise local
Gaussian evidence genuinely integrable before Fubini is used. -/
theorem isCompact_euclideanLocalInverse_image_of_isCompact
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (C : Set (WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)))
    (hC : IsCompact C)
    (hc1 : ∀ q ∈ C,
      ContDiffAt ℝ 1
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x) q) :
    IsCompact
      ((euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) '' C) := by
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x
  have hXi : ContinuousOn Xi C := by
    intro q hq
    exact (hc1 q hq).continuousAt.continuousWithinAt
  exact hC.image_of_continuousOn hXi

/-- The literal physical image of a compact COV cell has finite Gaussian
evidence at every fixed noise level.  This is the left-side integrability
needed by the real local COV/Fubini route.  It deliberately says nothing
about rescaled normal tails or a countable-cell envelope. -/
theorem integrableOn_euclideanLocalInverse_image_gaussianWeightedLikelihood
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (x : NSRSAmbient d)
    (C : Set (WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)))
    (hC : IsCompact C)
    (hc1 : ∀ q ∈ C,
      ContDiffAt ℝ 1
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x) q)
    (epsilon : ℝ) :
    IntegrableOn (fun z =>
      (prior.normalizingConstant * data.gaussianWeight z) *
        residualGaussianLikelihood data epsilon z)
      ((euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) '' C) volume := by
  exact prior.integrableOn_gaussianDensity_mul_residualGaussianLikelihood_of_isCompact
    hclean epsilon _
    (isCompact_euclideanLocalInverse_image_of_isCompact data hclean x C hC hc1)

/-- The live-Jacobian integrand on a compact inverse COV cell is integrable
once the same physical inverse is locally `C¹`.  This is the precise
right-side Fubini precondition for the square COV formula: it keeps the full
nonlinear determinant, derives its continuity from the actual inverse, and
does not freeze it at the cell base.  It remains a fixed-cell statement and
therefore does not provide N2's common rescaled `G_q` domination. -/
theorem integrableOn_euclideanLocalInverse_gaussianCOVIntegrand_of_isCompact
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (x : NSRSAmbient d)
    (C : Set (WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)))
    (hC : IsCompact C)
    (hc1 : ∀ q ∈ C,
      ContDiffAt ℝ 1
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x) q)
    (epsilon : ℝ) :
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    IntegrableOn (fun w =>
      |(fderiv ℝ (fun v => Xi (e v)) w).det| *
        ((prior.normalizingConstant * data.gaussianWeight (Xi (e w))) *
          residualGaussianLikelihood data epsilon (Xi (e w))))
      (e ⁻¹' C) volume := by
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let phi : NSRSAmbient d → NSRSAmbient d := fun w => Xi (e w)
  let S : Set (NSRSAmbient d) := e ⁻¹' C
  let density : NSRSAmbient d → ℝ := fun z =>
    (prior.normalizingConstant * data.gaussianWeight z) *
      residualGaussianLikelihood data epsilon z
  have hScompact : IsCompact S := by
    exact e.toHomeomorph.isCompact_preimage.mpr hC
  have hphi_c1 : ∀ w ∈ S, ContDiffAt ℝ 1 phi w := by
    intro w hw
    exact (hc1 (e w) hw).comp w e.contDiff.contDiffAt
  have hdet : ContinuousOn (fun w => |(fderiv ℝ phi w).det|) S := by
    intro w hw
    exact (ContinuousLinearMap.continuous_det.continuousAt.comp_continuousWithinAt
      ((hphi_c1 w hw).continuousAt_fderiv (by norm_num)).continuousWithinAt).abs
  have hdensity : Continuous density :=
    (prior.continuous_gaussianDensity).mul
      (continuous_residualGaussianLikelihood data hclean epsilon)
  have hweight : ContinuousOn (fun w => density (phi w)) S := by
    intro w hw
    exact hdensity.continuousAt.comp_continuousWithinAt (hphi_c1 w hw).continuousAt.continuousWithinAt
  have hintegrable : IntegrableOn (fun w => |(fderiv ℝ phi w).det| * density (phi w)) S volume :=
    (hdet.mul hweight).integrableOn_compact hScompact
  simpa [Xi, e, phi, S, density] using hintegrable

/-- The same live-Jacobian COV integrand is integrable on a compact owned
cell after multiplication by a continuous physical weight.  This is the
local numerator counterpart of the evidence integrability theorem above: it
uses the *same* inverse, cell, and determinant, while the caller supplies the
continuous weight.  In particular, a later bounded-Lipschitz argument does
not get to change the physical allocation or introduce a second compact-cell
integrability premise.

The conclusion is deliberately compact-cell only.  It does not assert the
global `G_q` envelope required for countable assembly. -/
theorem integrableOn_euclideanLocalInverse_gaussianCOVIntegrand_mul_continuousWeight_of_isCompact
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι}
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (C : Set (WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)))
    (hC : IsCompact C)
    (hc1 : ∀ q ∈ C,
      ContDiffAt ℝ 1
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x) q)
    (weight : NSRSAmbient d → ℝ) (hweight : Continuous weight) :
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    IntegrableOn (fun w =>
      |(fderiv ℝ (fun v => Xi (e v)) w).det| *
        weight (Xi (e w)))
      (e ⁻¹' C) volume := by
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let phi : NSRSAmbient d → NSRSAmbient d := fun w => Xi (e w)
  let S : Set (NSRSAmbient d) := e ⁻¹' C
  have hScompact : IsCompact S := by
    exact e.toHomeomorph.isCompact_preimage.mpr hC
  have hphi_c1 : ∀ w ∈ S, ContDiffAt ℝ 1 phi w := by
    intro w hw
    exact (hc1 (e w) hw).comp w e.contDiff.contDiffAt
  have hdet : ContinuousOn (fun w => |(fderiv ℝ phi w).det|) S := by
    intro w hw
    exact (ContinuousLinearMap.continuous_det.continuousAt.comp_continuousWithinAt
      ((hphi_c1 w hw).continuousAt_fderiv (by norm_num)).continuousWithinAt).abs
  have hweightphi : ContinuousOn (fun w => weight (phi w)) S := by
    intro w hw
    exact hweight.continuousAt.comp_continuousWithinAt
      (hphi_c1 w hw).continuousAt.continuousWithinAt
  have hintegrable : IntegrableOn
      (fun w => |(fderiv ℝ phi w).det| * weight (phi w)) S volume :=
    (hdet.mul hweightphi).integrableOn_compact hScompact
  simpa [Xi, e, phi, S] using hintegrable

/-- The local COV integrability precondition is available on one actual
owned NSR-S cell without asking a downstream caller to reconstruct its
regularity.  The returned cell is the same compact Euclidean inverse cell
used by the square COV theorem, and its existing `C¹` certificate is exactly
what is consumed to keep the live determinant integrable.  This remains a
finite-noise, one-cell result; it neither introduces a tail budget nor
identifies a fixed-level Hausdorff density. -/
theorem exists_compact_owned_euclideanLocalInverseCOVIntegrableCell
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d)
    [MeasurableSpace ((fderiv ℝ data.forward x).toLinearMap.range)]
    [BorelSpace ((fderiv ℝ data.forward x).toLinearMap.range)]
    [MeasurableSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)]
    [BorelSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)]
    (epsilon : ℝ) :
    ∃ K : NNReal, ∃ r : ℝ, 0 < r ∧
      let q0 := euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x
      let C := Metric.closedBall q0 r
      let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x
      let e := euclideanRankSelectedProductDerivativeEquiv data.forward
        (hclean.1.of_le (by norm_num)) x
      IsCompact C ∧ MeasurableSet C ∧ LipschitzOnWith K Xi C ∧ C ⊆
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).target ∧
      (∀ q ∈ C,
        Xi q = (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm q ∧
        ContDiffAt ℝ 1 Xi q ∧
        (Xi q ∈ data.stratum alpha ↔ q.fst =
          derivativeRangeProjection (fderiv ℝ data.forward x) (data.forward x))) ∧
      IntegrableOn (fun w =>
        |(fderiv ℝ (fun v => Xi (e v)) w).det| *
          ((prior.normalizingConstant * data.gaussianWeight (Xi (e w))) *
            residualGaussianLikelihood data epsilon (Xi (e w))))
        (e ⁻¹' C) volume := by
  rcases exists_compact_owned_euclideanLocalInverseCOVCell
      data hclean howner alpha hx target_to_ambient with
    ⟨K, r, hr, hcompact, _hmeas, hlip, htarget, hcell, _hcov⟩
  have hmeas : MeasurableSet (Metric.closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x) r) :=
    Metric.isClosed_closedBall.measurableSet
  refine ⟨K, r, hr, hcompact, hmeas, hlip, htarget, hcell, ?_⟩
  exact integrableOn_euclideanLocalInverse_gaussianCOVIntegrand_of_isCompact
    hclean prior x _ hcompact (fun q hq => (hcell q hq).2.1) epsilon

/-- Exact finite-noise evidence identity on one actual Euclidean inverse COV
cell.  The left side is integrated against the genuine compatible prior; the
right side is a volume integral pulled back through the literal map
`Xi ∘ DΦₓ`.  Its determinant is intentionally left live. -/
theorem integralOn_euclideanLocalInverse_image_residualGaussianLikelihood_eq_gaussianCOV
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (x : NSRSAmbient d)
    (C : Set (WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)))
    (hC : MeasurableSet C)
    (htarget : C ⊆ (euclideanRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x).target)
    (hagree : ∀ q ∈ C,
      euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x q =
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm q)
    (hc1 : ∀ q ∈ C,
      ContDiffAt ℝ 1
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x) q)
    (epsilon : ℝ) :
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    (∫ z in Xi '' C, residualGaussianLikelihood data epsilon z ∂mu) =
      ∫ w in e ⁻¹' C,
        |(fderiv ℝ (fun v => Xi (e v)) w).det| *
          ((prior.normalizingConstant * data.gaussianWeight (Xi (e w))) *
            residualGaussianLikelihood data epsilon (Xi (e w))) := by
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  have himage : MeasurableSet (Xi '' C) := by
    exact measurableSet_euclideanLocalInverse_image data hclean x C hC htarget hagree hc1
  calc
    (∫ z in Xi '' C, residualGaussianLikelihood data epsilon z ∂mu) =
        ∫ z in Xi '' C,
          (prior.normalizingConstant * data.gaussianWeight z) *
            residualGaussianLikelihood data epsilon z ∂volume := by
              exact VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility.setIntegral_residualGaussianLikelihood_eq_gaussianWeighted_volume
                prior (Xi '' C) himage epsilon
    _ = ∫ w in e ⁻¹' C,
        |(fderiv ℝ (fun v => Xi (e v)) w).det| *
          ((prior.normalizingConstant * data.gaussianWeight (Xi (e w))) *
            residualGaussianLikelihood data epsilon (Xi (e w))) := by
              simpa [Xi, e, mul_assoc] using
                (integralOn_euclideanLocalInverse_image_eq_integralOn_actualDerivative
                  data hclean x C hC htarget hagree hc1
                  (fun z => (prior.normalizingConstant * data.gaussianWeight z) *
                    residualGaussianLikelihood data epsilon z))

/-- The same COV bridge for a bounded-Lipschitz numerator.  It has exactly
the same physical cell and live Jacobian as the evidence theorem, preventing
later numerator and denominator arguments from drifting to different covers.
-/
theorem integralOn_euclideanLocalInverse_image_test_mul_residualGaussianLikelihood_eq_gaussianCOV
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (x : NSRSAmbient d)
    (C : Set (WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)))
    (hC : MeasurableSet C)
    (htarget : C ⊆ (euclideanRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x).target)
    (hagree : ∀ q ∈ C,
      euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x q =
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm q)
    (hc1 : ∀ q ∈ C,
      ContDiffAt ℝ 1
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x) q)
    (test : NSRSAmbient d → ℝ) (epsilon : ℝ) :
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    (∫ z in Xi '' C, test z * residualGaussianLikelihood data epsilon z ∂mu) =
      ∫ w in e ⁻¹' C,
        |(fderiv ℝ (fun v => Xi (e v)) w).det| *
          ((prior.normalizingConstant * data.gaussianWeight (Xi (e w))) *
            (test (Xi (e w)) * residualGaussianLikelihood data epsilon (Xi (e w)))) := by
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  have himage : MeasurableSet (Xi '' C) := by
    exact measurableSet_euclideanLocalInverse_image data hclean x C hC htarget hagree hc1
  calc
    (∫ z in Xi '' C, test z * residualGaussianLikelihood data epsilon z ∂mu) =
        ∫ z in Xi '' C,
          (prior.normalizingConstant * data.gaussianWeight z) *
            (test z * residualGaussianLikelihood data epsilon z) ∂volume := by
              exact VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility.setIntegral_test_mul_residualGaussianLikelihood_eq_gaussianWeighted_volume
                prior (Xi '' C) himage test epsilon
    _ = ∫ w in e ⁻¹' C,
        |(fderiv ℝ (fun v => Xi (e v)) w).det| *
          ((prior.normalizingConstant * data.gaussianWeight (Xi (e w))) *
            (test (Xi (e w)) * residualGaussianLikelihood data epsilon (Xi (e w)))) := by
              simpa [Xi, e, mul_assoc] using
                (integralOn_euclideanLocalInverse_image_eq_integralOn_actualDerivative
                  data hclean x C hC htarget hagree hc1
                  (fun z => (prior.normalizingConstant * data.gaussianWeight z) *
                    (test z * residualGaussianLikelihood data epsilon z)))

end

end VPSP.P2NSRSEuclideanLocalGaussianCOV

#print axioms VPSP.P2NSRSEuclideanLocalGaussianCOV.measurableSet_euclideanLocalInverse_image
#print axioms VPSP.P2NSRSEuclideanLocalGaussianCOV.isCompact_euclideanLocalInverse_image_of_isCompact
#print axioms VPSP.P2NSRSEuclideanLocalGaussianCOV.integrableOn_euclideanLocalInverse_image_gaussianWeightedLikelihood
#print axioms VPSP.P2NSRSEuclideanLocalGaussianCOV.integrableOn_euclideanLocalInverse_gaussianCOVIntegrand_of_isCompact
#print axioms VPSP.P2NSRSEuclideanLocalGaussianCOV.integrableOn_euclideanLocalInverse_gaussianCOVIntegrand_mul_continuousWeight_of_isCompact
#print axioms VPSP.P2NSRSEuclideanLocalGaussianCOV.exists_compact_owned_euclideanLocalInverseCOVIntegrableCell
#print axioms VPSP.P2NSRSEuclideanLocalGaussianCOV.integralOn_euclideanLocalInverse_image_residualGaussianLikelihood_eq_gaussianCOV
#print axioms VPSP.P2NSRSEuclideanLocalGaussianCOV.integralOn_euclideanLocalInverse_image_test_mul_residualGaussianLikelihood_eq_gaussianCOV
