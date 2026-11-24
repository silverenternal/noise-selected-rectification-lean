import Research.NoiseSelectedRectification.N2WithinCellAffineGap20260926
import Research.NoiseSelectedRectification.N2NearLevelCanonicalSubcellCOVAssembly20260926
import Research.NoiseSelectedRectification.P2NSRSGaussianPriorCompatibility
import Research.NoiseSelectedRectification.P2NSRSEuclideanProductCoordinate

/-! Exact Gaussian likelihood transport by the selected physical inverse. -/

namespace VPSP.N2SelectedCellPhysicalInverseCOV20260926

open Set MeasureTheory Filter Topology
open VPSP.P1OrthogonalSubmersionProductChart
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1RankSelectedProductCoV
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCanonicalCellCover
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.N2SelectedCellGapGeometry20260926
open VPSP.N2WithinCellAffineGap20260926
open VPSP.N2NearLevelCanonicalSubcellCOVAssembly20260926

noncomputable section

/-- The reciprocal of the actual selected square-chart Jacobian, evaluated
at the selected physical inverse. -/
def selectedCellInverseJacobian
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) (w : NSRSAmbient d) : ℝ :=
  (|(localCOVCellDerivative data hclean
    (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)
    (nearLevelCanonicalAllocationTargetToAmbient data hclean howner hnonescape hne n)
    (selectedCellPhysicalInverse data hclean howner hnonescape hne n w)).det|)⁻¹

/-- Exact coordinate conversion from the selected ambientized inverse to the
Euclidean IFT partial inverse. The strict Euclidean `Xi` still requires a
separate germ-agreement premise. -/
theorem selectedCellPhysicalInverse_eq_euclideanChart_symm
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) (w : NSRSAmbient d) :
    selectedCellPhysicalInverse data hclean howner hnonescape hne n w =
      (euclideanRankSelectedProductChart data.forward (hclean.1.of_le (by norm_num))
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)).symm
        (WithLp.toLp 2
          ((nearLevelCanonicalAllocationTargetToAmbient data hclean howner hnonescape hne n).symm w)) := by
  rfl

/-- At a converted coordinate where the strict Euclidean inverse has the
required local agreement, it agrees pointwise with the selected inverse. -/
theorem selectedCellPhysicalInverse_eq_euclideanLocalInverse_of_germ
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) (w : NSRSAmbient d)
    (hlocal :
      euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num))
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)
        =ᶠ[𝓝 (WithLp.toLp 2
          ((nearLevelCanonicalAllocationTargetToAmbient data hclean howner hnonescape hne n).symm w))]
      (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num))
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)).symm) :
    selectedCellPhysicalInverse data hclean howner hnonescape hne n w =
      euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num))
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)
        (WithLp.toLp 2
          ((nearLevelCanonicalAllocationTargetToAmbient data hclean howner hnonescape hne n).symm w)) := by
  rw [selectedCellPhysicalInverse_eq_euclideanChart_symm]
  exact (hlocal.self_of_nhds).symm

/-- The selected topological inverse is `C¹` at every point of the actual
allocated chart image. -/
theorem selectedCellPhysicalInverse_contDiffAt
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    (w : NSRSAmbient d)
    (hw : w ∈ selectedCellChartImage data hclean howner hnonescape hne n) :
    ContDiffAt ℝ 1 (selectedCellPhysicalInverse data hclean howner hnonescape hne n) w := by
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let chart := rankSelectedOrthogonalProductChart data.forward
    (hclean.1.of_le (by norm_num)) x
  let e := nearLevelCanonicalAllocationTargetToAmbient data hclean howner hnonescape hne n
  let cell := nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n
  obtain ⟨z, hz, hwz⟩ := hw
  have hsource : z ∈ chart.source := by
    have hsub := nearLevelCanonicalAllocatedCell_subset_canonicalSourceOfIndex
      data hclean howner hnonescape hne n hz
    have hcert := (reciprocalGridCanonicalOwnedCOVCell_spec data hclean howner
      (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n)
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n)).2.2.1
    exact hcert (by simpa only [x, canonicalSourceOfIndex,
      reciprocalGridCanonicalOwnedCOVCellSource, localCOVCellSource,
      nearLevelCanonicalAllocationIndex, nearLevelCanonicalAllocationLabel,
      nearLevelCanonicalAllocationBase] using hsub)
  have hdet : (fderiv ℝ (localCOVCellChart data hclean x e) z).det ≠ 0 := by
    let α := nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n
    let base : data.stratum α := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    have hcert := reciprocalGridCanonicalOwnedCOVCell_spec data hclean howner α base
    have hsub := nearLevelCanonicalAllocatedCell_subset_canonicalSourceOfIndex
      data hclean howner hnonescape hne n hz
    have hpositive := lt_of_lt_of_le hcert.2.1
      (hcert.2.2.2.2.2.2.2.1 z (by simpa only [base, α, canonicalSourceOfIndex,
        reciprocalGridCanonicalOwnedCOVCellSource, localCOVCellSource,
        nearLevelCanonicalAllocationIndex, nearLevelCanonicalAllocationLabel,
        nearLevelCanonicalAllocationBase] using hsub))
    exact abs_ne_zero.mp (ne_of_gt (by simpa only [x, e, localCOVCellDerivative,
      nearLevelCanonicalAllocationTargetToAmbient] using hpositive))
  have htarget : e.symm w ∈ chart.target := by
    rw [← hwz]
    change e.symm (e (chart z)) ∈ chart.target
    simpa using chart.map_source hsource
  have hvalue : chart.symm (e.symm w) = z := by
    rw [← hwz]
    change chart.symm (e.symm (e (chart z))) = z
    simpa using chart.left_inv hsource
  have hregular :=
    VPSP.P1RankSelectedProductChartRegularity.contDiffAt_rankSelectedOrthogonalProductChart_symm_of_ambientDet_ne_zero
      data.forward (hclean.1.of_le (by norm_num)) x e (e.symm w) htarget (by
        rw [hvalue]
        simpa only [localCOVCellChart] using hdet)
  change ContDiffAt ℝ 1 (fun q => chart.symm (e.symm q)) w
  exact hregular.comp w e.symm.contDiff.contDiffAt

/-- On the literal selected chart image, the reciprocal forward determinant
is the absolute determinant of the Fréchet derivative of the actual selected
physical inverse. -/
theorem selectedCellInverseJacobian_eq_abs_det_fderiv
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    (w : NSRSAmbient d)
    (hw : w ∈ selectedCellChartImage data hclean howner hnonescape hne n) :
    selectedCellInverseJacobian data hclean howner hnonescape hne n w =
      |(fderiv ℝ (selectedCellPhysicalInverse data hclean howner hnonescape hne n) w).det| := by
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let chart := rankSelectedOrthogonalProductChart data.forward
    (hclean.1.of_le (by norm_num)) x
  let e := nearLevelCanonicalAllocationTargetToAmbient data hclean howner hnonescape hne n
  let φ := localCOVCellChart data hclean x e
  let ψ := selectedCellPhysicalInverse data hclean howner hnonescape hne n
  obtain ⟨z, hz, hwz⟩ := hw
  have hsource : z ∈ chart.source := by
    have hsub := nearLevelCanonicalAllocatedCell_subset_canonicalSourceOfIndex
      data hclean howner hnonescape hne n hz
    have hcert := (reciprocalGridCanonicalOwnedCOVCell_spec data hclean howner
      (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n)
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n)).2.2.1
    exact hcert (by simpa only [x, canonicalSourceOfIndex,
      reciprocalGridCanonicalOwnedCOVCellSource, localCOVCellSource,
      nearLevelCanonicalAllocationIndex, nearLevelCanonicalAllocationLabel,
      nearLevelCanonicalAllocationBase] using hsub)
  have htarget : e.symm w ∈ chart.target := by
    rw [← hwz]
    change e.symm (e (chart z)) ∈ chart.target
    simpa using chart.map_source hsource
  have hevent : (fun v => φ (ψ v)) =ᶠ[𝓝 w] id := by
    have hmem : ∀ᶠ v in 𝓝 w, e.symm v ∈ chart.target :=
      e.symm.continuous.continuousAt.eventually_mem (chart.open_target.mem_nhds htarget)
    filter_upwards [hmem] with v hv
    change e (chart (chart.symm (e.symm v))) = v
    rw [chart.right_inv hv]
    exact e.apply_symm_apply v
  have hφ : HasFDerivAt φ (fderiv ℝ φ (ψ w)) (ψ w) :=
    ((VPSP.P1RankSelectedProductChartRegularity.contDiff_ambientizedRankSelectedProductChart
      data.forward (hclean.1.of_le (by norm_num)) x e).differentiable
      one_ne_zero (ψ w)).hasFDerivAt
  have hψ : HasFDerivAt ψ (fderiv ℝ ψ w) w :=
    ((selectedCellPhysicalInverse_contDiffAt data hclean howner hnonescape hne n w
      ⟨z, hz, hwz⟩).differentiableAt (by norm_num)).hasFDerivAt
  have hcomp : HasFDerivAt (fun v => φ (ψ v))
      ((fderiv ℝ φ (ψ w)).comp (fderiv ℝ ψ w)) w := hφ.comp w hψ
  have hid : HasFDerivAt (fun v => φ (ψ v)) (ContinuousLinearMap.id ℝ _) w :=
    (hasFDerivAt_id w).congr_of_eventuallyEq hevent
  have hder : (fderiv ℝ φ (ψ w)).comp (fderiv ℝ ψ w) =
      ContinuousLinearMap.id ℝ _ := hcomp.unique hid
  have hdet : (fderiv ℝ φ (ψ w)).det * (fderiv ℝ ψ w).det = 1 := by
    have h := congrArg (fun A : NSRSAmbient d →ₗ[ℝ] NSRSAmbient d => A.det)
      (congrArg ContinuousLinearMap.toLinearMap hder)
    change LinearMap.det ((fderiv ℝ φ (ψ w)).toLinearMap.comp
      (fderiv ℝ ψ w).toLinearMap) = LinearMap.det (LinearMap.id) at h
    simpa only [LinearMap.det_comp, LinearMap.det_id] using h
  have habs : |(fderiv ℝ φ (ψ w)).det| * |(fderiv ℝ ψ w).det| = 1 := by
    rw [← abs_mul, hdet, abs_one]
  have hnonzero : |(fderiv ℝ φ (ψ w)).det| ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at habs
    norm_num at habs
  change |(fderiv ℝ φ (ψ w)).det|⁻¹ = |(fderiv ℝ ψ w).det|
  calc
    |(fderiv ℝ φ (ψ w)).det|⁻¹ =
        |(fderiv ℝ φ (ψ w)).det|⁻¹ * 1 := (mul_one _).symm
    _ = |(fderiv ℝ φ (ψ w)).det|⁻¹ *
        (|(fderiv ℝ φ (ψ w)).det| * |(fderiv ℝ ψ w).det|) := by rw [habs]
    _ = |(fderiv ℝ ψ w).det| := by rw [← mul_assoc, inv_mul_cancel₀ hnonzero, one_mul]

/-- Exact real Gaussian likelihood COV on the *whole allocated physical cell*.
The inverse Jacobian is the reciprocal of the genuine nonlinear chart
determinant at the actual selected physical inverse. -/
theorem selectedCell_gaussianLikelihood_inverseCOV
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    {mu : Measure (NSRSAmbient d)} (prior : GaussianPriorCompatibility data mu)
    (epsilon : ℝ) :
    (∫ z in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
      residualGaussianLikelihood data epsilon z ∂mu) =
    ∫ w in selectedCellChartImage data hclean howner hnonescape hne n,
      selectedCellInverseJacobian data hclean howner hnonescape hne n w *
        ((prior.normalizingConstant *
          data.gaussianWeight
            (selectedCellPhysicalInverse data hclean howner hnonescape hne n w)) *
          residualGaussianLikelihood data epsilon
            (selectedCellPhysicalInverse data hclean howner hnonescape hne n w)) := by
  let cell := nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n
  let chart := localCOVCellChart data hclean
    (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)
    (nearLevelCanonicalAllocationTargetToAmbient data hclean howner hnonescape hne n)
  let D := localCOVCellDerivative data hclean
    (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)
    (nearLevelCanonicalAllocationTargetToAmbient data hclean howner hnonescape hne n)
  let inv := selectedCellPhysicalInverse data hclean howner hnonescape hne n
  let density := fun z : NSRSAmbient d =>
    (prior.normalizingConstant * data.gaussianWeight z) *
      residualGaussianLikelihood data epsilon z
  have hmeas : MeasurableSet cell :=
    measurableSet_nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n
  have hprior := prior.setIntegral_residualGaussianLikelihood_eq_gaussianWeighted_volume
    cell hmeas epsilon
  rw [hprior]
  have hcov := integralOn_nearLevelCanonicalAllocatedCell_chart_image_eq_integralOn_actualDerivative
    data hclean howner hnonescape hne n
    (fun w => (|(D (inv w)).det|)⁻¹ * density (inv w))
  change (∫ w in chart '' cell, (|(D (inv w)).det|)⁻¹ * density (inv w)) =
    ∫ z in cell, |(D z).det| *
      ((|(D (inv (chart z))).det|)⁻¹ * density (inv (chart z))) at hcov
  have hinv : ∀ z ∈ cell, inv (chart z) = z := by
    intro z hz
    change (rankSelectedOrthogonalProductChart data.forward
      (hclean.1.of_le (by norm_num))
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)).symm
      ((nearLevelCanonicalAllocationTargetToAmbient data hclean howner hnonescape hne n).symm
        (chart z)) = z
    have hsub := nearLevelCanonicalAllocatedCell_subset_canonicalSourceOfIndex
      data hclean howner hnonescape hne n hz
    have hcert := (reciprocalGridCanonicalOwnedCOVCell_spec data hclean howner
      (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n)
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n)).2.2.1
    have hs : z ∈ (rankSelectedOrthogonalProductChart data.forward
      (hclean.1.of_le (by norm_num))
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)).source :=
      hcert (by simpa only [canonicalSourceOfIndex,
        reciprocalGridCanonicalOwnedCOVCellSource, localCOVCellSource,
        nearLevelCanonicalAllocationIndex, nearLevelCanonicalAllocationLabel,
        nearLevelCanonicalAllocationBase] using hsub)
    simpa only [chart, localCOVCellChart, ambientizedRankSelectedProductChart,
      ContinuousLinearEquiv.symm_apply_apply] using
      (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num))
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)).left_inv hs
  have hdet : ∀ z ∈ cell, |(D z).det| ≠ 0 := by
    intro z hz
    let α := nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n
    let x : data.stratum α := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    have hcert := reciprocalGridCanonicalOwnedCOVCell_spec data hclean howner α x
    have hs := nearLevelCanonicalAllocatedCell_subset_canonicalSourceOfIndex
      data hclean howner hnonescape hne n hz
    have hpositive := lt_of_lt_of_le hcert.2.1
      (hcert.2.2.2.2.2.2.2.1 z (by simpa only [x, α, canonicalSourceOfIndex,
        reciprocalGridCanonicalOwnedCOVCellSource, localCOVCellSource,
        nearLevelCanonicalAllocationIndex, nearLevelCanonicalAllocationLabel,
        nearLevelCanonicalAllocationBase] using hs))
    exact ne_of_gt (by simpa only [D, nearLevelCanonicalAllocationTargetToAmbient] using hpositive)
  have hpoint : ∀ z ∈ cell,
      |(D z).det| * ((|(D (inv (chart z))).det|)⁻¹ * density (inv (chart z))) =
        density z := by
    intro z hz
    rw [hinv z hz]
    rw [← mul_assoc, mul_inv_cancel₀ (hdet z hz), one_mul]
  have hright : (∫ z in cell,
      |(D z).det| * ((|(D (inv (chart z))).det|)⁻¹ * density (inv (chart z)))) =
      ∫ z in cell, density z := by
    apply MeasureTheory.setIntegral_congr_fun hmeas
    exact hpoint
  rw [hright] at hcov
  simpa only [selectedCellChartImage, selectedCellInverseJacobian,
    chart, D, inv, density] using hcov.symm

/-- The whole-cell likelihood formula with the literal Fréchet derivative
of the actual selected physical inverse as Jacobian. -/
theorem selectedCell_gaussianLikelihood_fderiv_inverseCOV
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    {mu : Measure (NSRSAmbient d)} (prior : GaussianPriorCompatibility data mu)
    (epsilon : ℝ) :
    (∫ z in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
      residualGaussianLikelihood data epsilon z ∂mu) =
    ∫ w in selectedCellChartImage data hclean howner hnonescape hne n,
      |(fderiv ℝ (selectedCellPhysicalInverse data hclean howner hnonescape hne n) w).det| *
        ((prior.normalizingConstant *
          data.gaussianWeight
            (selectedCellPhysicalInverse data hclean howner hnonescape hne n w)) *
          residualGaussianLikelihood data epsilon
            (selectedCellPhysicalInverse data hclean howner hnonescape hne n w)) := by
  rw [selectedCell_gaussianLikelihood_inverseCOV data hclean howner hnonescape hne n prior epsilon]
  apply MeasureTheory.setIntegral_congr_fun
    (VPSP.N2NearLevelCanonicalSubcellCOVAssembly20260926.measurableSet_nearLevelCanonicalAllocatedCell_chart_image
      data hclean howner hnonescape hne n)
  intro w hw
  dsimp only
  rw [selectedCellInverseJacobian_eq_abs_det_fderiv data hclean howner hnonescape hne n w hw]

end
end VPSP.N2SelectedCellPhysicalInverseCOV20260926

#print axioms VPSP.N2SelectedCellPhysicalInverseCOV20260926.selectedCell_gaussianLikelihood_inverseCOV
#print axioms VPSP.N2SelectedCellPhysicalInverseCOV20260926.selectedCellPhysicalInverse_contDiffAt
#print axioms VPSP.N2SelectedCellPhysicalInverseCOV20260926.selectedCellInverseJacobian_eq_abs_det_fderiv
#print axioms VPSP.N2SelectedCellPhysicalInverseCOV20260926.selectedCell_gaussianLikelihood_fderiv_inverseCOV
#print axioms VPSP.N2SelectedCellPhysicalInverseCOV20260926.selectedCellPhysicalInverse_eq_euclideanChart_symm
#print axioms VPSP.N2SelectedCellPhysicalInverseCOV20260926.selectedCellPhysicalInverse_eq_euclideanLocalInverse_of_germ
