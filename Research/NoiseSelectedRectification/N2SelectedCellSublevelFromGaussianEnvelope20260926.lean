import Research.NoiseSelectedRectification.N2SelectedCellRankPowerFromCurvedImage20260926
import Research.NoiseSelectedRectification.N2RestrictedSublevelGaussianTail20260926
import Research.NoiseSelectedRectification.N2GaussianTangentTranslationEnvelope20260926
import Research.NoiseSelectedRectification.N2SelectedCellSublevelChargeAssembly20260926

/-! The already proved full-cell Gaussian likelihood estimate forces a
residual-sublevel power estimate on the *same actual selected physical cell*.
This closes the local existence of a finite coefficient, not its countable
summability against the intrinsic owner budget. -/

namespace VPSP.N2SelectedCellSublevelFromGaussianEnvelope20260926

open Set MeasureTheory Filter Topology
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2LinearProductRescaling
open VPSP.N2SelectedCellInverseJacobianLocalBound20260926
open VPSP.N2GaussianTangentTranslationEnvelope20260926
open VPSP.N2SelectedCellSublevelChargeAssembly20260926
open VPSP.N2ActualSelectedTailPriorMass20260926
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.N2SelectedCellRankPowerFromCurvedImage20260926
open VPSP.N2RestrictedSublevelGaussianTail20260926
open VPSP.P2SublevelEvidencePowerLaw

noncomputable section

/-- The complete, explicit sublevel coefficient induced by the already
proved whole-cell inverse-COV Gaussian envelope. No arbitrary local
constant is chosen here. -/
def selectedCellExplicitSublevelCharge
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    {mu : Measure (NSRSAmbient d)}
    (prior : GaussianPriorCompatibility data mu) : ℝ :=
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let L := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)
  Real.exp (1 / 2) * (linearProductHaarFactor L : ℝ) *
    ((selectedCellDeterminantFloor data hclean howner hnonescape hne n)⁻¹ *
      prior.normalizingConstant * Real.exp (‖x‖ ^ 2 / 2)) *
    (∫ a : (fderiv ℝ data.forward x).toLinearMap.range,
      Real.exp (-‖a‖ ^ 2 / 2)) *
    (∫ u : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker,
      Real.exp (-‖u‖ ^ 2 / 4))

theorem selectedCellExplicitSublevelCharge_nonneg
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    {mu : Measure (NSRSAmbient d)}
    (prior : GaussianPriorCompatibility data mu) :
    0 ≤ selectedCellExplicitSublevelCharge data hclean howner hnonescape hne n prior := by
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let L := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)
  have hL : 0 ≤ (linearProductHaarFactor L : ℝ) :=
    (linearProductHaarFactor_pos L).le
  have hnormal : 0 ≤ (∫ a : (fderiv ℝ data.forward x).toLinearMap.range,
      Real.exp (-‖a‖ ^ 2 / 2)) :=
    integral_nonneg (fun _ => Real.exp_nonneg _)
  have htangent : 0 ≤ (∫ u : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker,
      Real.exp (-‖u‖ ^ 2 / 4)) :=
    integral_nonneg (fun _ => Real.exp_nonneg _)
  have hdet : 0 ≤ (selectedCellDeterminantFloor data hclean howner hnonescape hne n)⁻¹ :=
    inv_nonneg.mpr (selectedCellDeterminantFloor_pos data hclean howner hnonescape hne n).le
  have hprior : 0 ≤ prior.normalizingConstant := prior.normalizingConstant_pos.le
  change 0 ≤ Real.exp (1 / 2) * (linearProductHaarFactor L : ℝ) *
    ((selectedCellDeterminantFloor data hclean howner hnonescape hne n)⁻¹ *
      prior.normalizingConstant * Real.exp (‖x‖ ^ 2 / 2)) *
    (∫ a : (fderiv ℝ data.forward x).toLinearMap.range,
      Real.exp (-‖a‖ ^ 2 / 2)) *
    (∫ u : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker,
      Real.exp (-‖u‖ ^ 2 / 4))
  positivity

/-- Exact selected-cell sublevel bound with the explicit centre/determinant
coefficient. The only added assumption is that the physical prior is a
probability measure, needed for the real sublevel-mass converse. -/
theorem actualSelectedCell_sublevel_le_explicit_charge
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    {mu : Measure (NSRSAmbient d)} [IsProbabilityMeasure mu]
    (prior : GaussianPriorCompatibility data mu)
    {t : ℝ} (ht : 0 < t) :
    mu.real (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ∩
      {z | ‖data.residual z‖ ≤ t}) ≤
      selectedCellExplicitSublevelCharge data hclean howner hnonescape hne n prior *
        t ^ Module.finrank ℝ
          (fderiv ℝ data.forward
            (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n :
              NSRSAmbient d)).toLinearMap.range := by
  have hrho : Measurable (fun z : NSRSAmbient d => ‖data.residual z‖) := by
    unfold NSRSFibreSkeleton.residual
    exact ((hclean.1.continuous.sub continuous_const).norm).measurable
  have hsub := restricted_sublevelMass_le_exp_half_mul_gaussianEvidence
    mu (fun z => ‖data.residual z‖) hrho (fun z => norm_nonneg _)
    (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n)
    (measurableSet_nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n)
    ht
  have hgauss := selectedCell_likelihood_le_global_tangentGaussian_charge
    data hclean howner hnonescape hne n prior ht
  have hscaled := mul_le_mul_of_nonneg_left hgauss (Real.exp_nonneg (1 / 2))
  change mu.real (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ∩
      {z | ‖data.residual z‖ ≤ t}) ≤
      Real.exp (1 / 2) *
        (∫ z in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
          residualGaussianLikelihood data t z ∂mu) at hsub
  have hcombined := hsub.trans hscaled
  unfold selectedCellExplicitSublevelCharge
  convert hcombined using 1
  · rfl
  · dsimp only
    ring

/-- Every true selected promoted cell has a residual-sublevel power bound at
its own derivative rank under the genuine probability prior. The coefficient
is inherited from its whole curved-image Gaussian COV, so no zero-section
substitution or local image truncation is used. -/
theorem exists_actualSelectedCell_sublevel_le_rank_power
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    {mu : Measure (NSRSAmbient d)} [IsProbabilityMeasure mu]
    (prior : GaussianPriorCompatibility data mu) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t →
      mu.real (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ∩
        {z | ‖data.residual z‖ ≤ t}) ≤
        K * t ^ Module.finrank ℝ
          (fderiv ℝ data.forward
            (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n :
              NSRSAmbient d)).toLinearMap.range := by
  obtain ⟨K, hKnonneg, hK⟩ := exists_selectedCell_likelihood_le_noise_pow_rank
    data hclean howner hnonescape hne n prior
  refine ⟨Real.exp (1 / 2) * K,
    mul_nonneg (Real.exp_nonneg _) hKnonneg, ?_⟩
  intro t ht
  have hrho : Measurable (fun z : NSRSAmbient d => ‖data.residual z‖) := by
    unfold NSRSFibreSkeleton.residual
    exact ((hclean.1.continuous.sub continuous_const).norm).measurable
  have hsub := restricted_sublevelMass_le_exp_half_mul_gaussianEvidence
    mu (fun z => ‖data.residual z‖) hrho (fun z => norm_nonneg _)
    (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n)
    (measurableSet_nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n)
    ht
  have hbound := hK t ht
  change (∫ z in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
    gaussianLikelihood (fun z => ‖data.residual z‖) t z ∂mu) ≤
      K * t ^ Module.finrank ℝ
        (fderiv ℝ data.forward
          (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n :
            NSRSAmbient d)).toLinearMap.range at hbound
  calc
    mu.real (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ∩
      {z | ‖data.residual z‖ ≤ t}) ≤
        Real.exp (1 / 2) *
          (∫ z in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
            gaussianLikelihood (fun z => ‖data.residual z‖) t z ∂mu) := hsub
    _ ≤ Real.exp (1 / 2) *
          (K * t ^ Module.finrank ℝ
            (fderiv ℝ data.forward
              (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n :
                NSRSAmbient d)).toLinearMap.range) :=
      mul_le_mul_of_nonneg_left hbound (Real.exp_nonneg _)
    _ = (Real.exp (1 / 2) * K) * t ^ Module.finrank ℝ
          (fderiv ℝ data.forward
            (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n :
              NSRSAmbient d)).toLinearMap.range := by ring

/-- A concrete conditional whole-allocation tail theorem with no hidden
per-cell constant: the charge is the explicit coefficient from the actual
inverse-COV Gaussian envelope. The remaining summability premise is stated
on precisely that coefficient; it has not been derived from owner `G_q`. -/
theorem exists_eventual_actualSelected_likelihood_tail_of_explicit_charge
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    {mu : Measure (NSRSAmbient d)} [IsProbabilityMeasure mu]
    (prior : GaussianPriorCompatibility data mu) (q : ℕ)
    (hrank : ∀ n, q ≤ Module.finrank ℝ
      (fderiv ℝ data.forward
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n :
          NSRSAmbient d)).toLinearMap.range)
    (hfinite : (∑' n, ENNReal.ofReal
      (selectedCellExplicitSublevelCharge data hclean howner hnonescape hne n prior)) ≠ ∞)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ z in allocatedTail
          (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne) N,
          residualGaussianLikelihood data epsilon z ∂mu) / epsilon ^ q < eta := by
  let charge : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal
    (selectedCellExplicitSublevelCharge data hclean howner hnonescape hne n prior)
  apply exists_eventual_actualSelected_likelihood_tail_of_sublevel_charge
    data hclean howner hnonescape hne mu charge hfinite
    (by norm_num : (0 : ℝ) < 2) q
  · intro n t ht htone
    have hcoeff : 0 ≤ selectedCellExplicitSublevelCharge
        data hclean howner hnonescape hne n prior :=
      selectedCellExplicitSublevelCharge_nonneg
        data hclean howner hnonescape hne n prior
    have hcell := actualSelectedCell_sublevel_le_explicit_charge
      data hclean howner hnonescape hne n prior ht
    have hpow : t ^ Module.finrank ℝ
        (fderiv ℝ data.forward
          (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n :
            NSRSAmbient d)).toLinearMap.range ≤ t ^ q :=
      pow_le_pow_of_le_one ht.le (by linarith) (hrank n)
    have hreal : mu.real
        (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ∩
          {z | ‖data.residual z‖ ≤ t}) ≤
        selectedCellExplicitSublevelCharge data hclean howner hnonescape hne n prior *
          t ^ q := hcell.trans (mul_le_mul_of_nonneg_left hpow hcoeff)
    have hmassfin : mu (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ∩
        {z | ‖data.residual z‖ ≤ t}) ≠ ∞ := measure_ne_top mu _
    calc
      mu (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ∩
        {z | ‖data.residual z‖ ≤ t}) =
          ENNReal.ofReal (mu.real
            (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ∩
              {z | ‖data.residual z‖ ≤ t})) :=
        (ofReal_measureReal hmassfin).symm
      _ ≤ ENNReal.ofReal
          (selectedCellExplicitSublevelCharge data hclean howner hnonescape hne n prior *
            t ^ q) := ENNReal.ofReal_mono hreal
      _ = charge n * ENNReal.ofReal (t ^ q) := by
        rw [ENNReal.ofReal_mul hcoeff]
  · exact heta

end
end VPSP.N2SelectedCellSublevelFromGaussianEnvelope20260926

#print axioms VPSP.N2SelectedCellSublevelFromGaussianEnvelope20260926.exists_actualSelectedCell_sublevel_le_rank_power
#print axioms VPSP.N2SelectedCellSublevelFromGaussianEnvelope20260926.selectedCellExplicitSublevelCharge_nonneg
#print axioms VPSP.N2SelectedCellSublevelFromGaussianEnvelope20260926.actualSelectedCell_sublevel_le_explicit_charge
#print axioms VPSP.N2SelectedCellSublevelFromGaussianEnvelope20260926.exists_eventual_actualSelected_likelihood_tail_of_explicit_charge
