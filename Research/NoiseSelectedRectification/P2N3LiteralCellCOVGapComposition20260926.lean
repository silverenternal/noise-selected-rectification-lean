import Research.NoiseSelectedRectification.P2N3LiteralCellLocalCOVComparison20260926

/-!
# Literal cell likelihood: covered chart plus an explicit Gaussian gap

The geometric premise on the uncovered part is essential. A single allocated
cell's complement includes other allocated cells, so it is not automatically
contained in the promoted Gaussian gap.
-/

namespace VPSP.P2N3LiteralCellCOVGapComposition20260926

open MeasureTheory Set
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSEuclideanInverseCOV
open VPSP.P2NSRSEuclideanLocalGaussianCOV
open VPSP.P2N3LiteralCellLocalCOVComparison20260926
open VPSP.P1EnergyGapPosteriorTail
open scoped ENNReal
open VPSP.P2N3LiteralPosteriorPhysicalCellMassBridge20260926

noncomputable section

/-- A literal promoted cell is bounded by its live-Jacobian chart charge plus
the explicit likelihood charge of the uncovered Gaussian gap. The latter
requires a genuine cell-specific containment hypothesis. -/
theorem literalPromotedCell_likelihood_le_liveCOV_add_gap
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (μ : Measure (NSRSAmbient d)) [IsProbabilityMeasure μ]
    (prior : GaussianPriorCompatibility data μ)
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
    (himage : MeasurableSet
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x '' C))
    (n : ℕ)
    (hgap : ∀ z ∈ nearLevelCanonicalAllocatedCell data hclean howner
        hnonescape hne n \
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x '' C),
        Classical.choose hnonescape ^ 2 ≤ residualEnergy data z)
    (ε : ℝ) (hε : 0 < ε) :
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    (∫ z in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
      residualGaussianLikelihood data ε z ∂μ) ≤
      (∫ w in e ⁻¹' C,
        |(fderiv ℝ (fun v => Xi (e v)) w).det| *
          ((prior.normalizingConstant * data.gaussianWeight (Xi (e w))) *
            residualGaussianLikelihood data ε (Xi (e w)))) +
        Real.exp (-(Classical.choose hnonescape ^ 2 / (2 * ε ^ 2))) := by
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let cell := nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n
  have hcell : MeasurableSet cell :=
    measurableSet_nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n
  have hint : Integrable (residualGaussianLikelihood data ε) μ := by
    rw [residualGaussianLikelihood_eq_energyGapLikelihood]
    exact VPSP.P1EnergyGapPosteriorTail.integrable_energyGapLikelihood μ
      (measurable_residualEnergy data hclean) (residualEnergy_nonneg data) hε
  have hsplit : (∫ z in cell, residualGaussianLikelihood data ε z ∂μ) =
      (∫ z in cell ∩ Xi '' C, residualGaussianLikelihood data ε z ∂μ) +
      (∫ z in cell \ Xi '' C, residualGaussianLikelihood data ε z ∂μ) := by
    have hunion : (cell ∩ Xi '' C) ∪ (cell \ Xi '' C) = cell := by
      ext z
      simp only [mem_union, mem_inter_iff, mem_sdiff]
      tauto
    conv_lhs => rw [← hunion]
    apply setIntegral_union₀
    · change μ ((cell ∩ Xi '' C) ∩ (cell \ Xi '' C)) = 0
      have hempty : (cell ∩ Xi '' C) ∩ (cell \ Xi '' C) = ∅ := by
        ext z
        simp only [mem_inter_iff, mem_sdiff, not_and, mem_empty_iff_false, iff_false]
        tauto
      rw [hempty, measure_empty]
    · exact (hcell.diff himage).nullMeasurableSet
    · exact hint.integrableOn
    · exact hint.integrableOn
  have hcovered :=
    literalPromotedCell_inter_localInverseImage_likelihood_le_liveCOV
      data hclean howner hnonescape hne μ prior x C hC htarget hagree hc1 ε hε n
  have hrest : (∫ z in cell \ Xi '' C,
      residualGaussianLikelihood data ε z ∂μ) ≤
      Real.exp (-(Classical.choose hnonescape ^ 2 / (2 * ε ^ 2))) := by
    rw [residualGaussianLikelihood_eq_energyGapLikelihood]
    simpa only [neg_div] using
      (setIntegral_energyGapLikelihood_le_gapExponential μ
        (measurable_residualEnergy data hclean) (residualEnergy_nonneg data)
        hε (cell \ Xi '' C) (hcell.diff himage) hgap)
  change (∫ z in cell, residualGaussianLikelihood data ε z ∂μ) ≤ _
  rw [hsplit]
  exact add_le_add hcovered hrest

/-- A caller can supply an explicit rank-scaled allocation of the live COV
charge and the nonzero Gaussian gap. This is exactly the raw same-cell
premise of the literal posterior-to-physical-image bridge. -/
theorem literalPromotedCell_likelihood_le_scaled_physical_image
    {d m : ℕ} {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (μ : Measure (NSRSAmbient d)) [IsProbabilityMeasure μ]
    (prior : GaussianPriorCompatibility data μ)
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
    (himage : MeasurableSet
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x '' C))
    (n : ℕ)
    (hgap : ∀ z ∈ nearLevelCanonicalAllocatedCell data hclean howner
        hnonescape hne n \
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x '' C),
        Classical.choose hnonescape ^ 2 ≤ residualEnergy data z)
    (rank : ℕ) (ε c : ℝ) (hε : 0 < ε)
    (ν : Measure X) (image : Set X) (q : X → ℝ≥0∞)
    (hbudget :
      (∫ w in (euclideanRankSelectedProductDerivativeEquiv data.forward
          (hclean.1.of_le (by norm_num)) x) ⁻¹' C,
        |(fderiv ℝ (fun v =>
            euclideanRankSelectedProductCoordinateLocalInverse data.forward
              (hclean.1.of_le (by norm_num)) x
              ((euclideanRankSelectedProductDerivativeEquiv data.forward
                (hclean.1.of_le (by norm_num)) x) v)) w).det| *
          ((prior.normalizingConstant * data.gaussianWeight
            (euclideanRankSelectedProductCoordinateLocalInverse data.forward
              (hclean.1.of_le (by norm_num)) x
              ((euclideanRankSelectedProductDerivativeEquiv data.forward
                (hclean.1.of_le (by norm_num)) x) w))) *
            residualGaussianLikelihood data ε
              (euclideanRankSelectedProductCoordinateLocalInverse data.forward
                (hclean.1.of_le (by norm_num)) x
                ((euclideanRankSelectedProductDerivativeEquiv data.forward
                  (hclean.1.of_le (by norm_num)) x) w)))) +
        Real.exp (-(Classical.choose hnonescape ^ 2 / (2 * ε ^ 2))) ≤
          (c * ε ^ rank) * (∫⁻ y, q y ∂ν.restrict image).toReal) :
    (∫ z in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
      residualGaussianLikelihood data ε z ∂μ) ≤
        (c * ε ^ rank) * (∫⁻ y, q y ∂ν.restrict image).toReal := by
  exact (literalPromotedCell_likelihood_le_liveCOV_add_gap
    data hclean howner hnonescape hne μ prior x C hC htarget hagree
    hc1 himage n hgap ε hε).trans hbudget

/-- The same explicit chart/gap budget and an independent evidence floor
give a normalized literal posterior bound on precisely this cell. -/
theorem literalPosterior_cell_mass_le_physical_image_of_COV_gap
    {d m : ℕ} {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (μ : Measure (NSRSAmbient d)) [IsProbabilityMeasure μ]
    (prior : GaussianPriorCompatibility data μ)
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
    (himage : MeasurableSet
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x '' C))
    (n : ℕ)
    (hgap : ∀ z ∈ nearLevelCanonicalAllocatedCell data hclean howner
        hnonescape hne n \
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x '' C),
        Classical.choose hnonescape ^ 2 ≤ residualEnergy data z)
    (rank : ℕ) (ε c : ℝ) (hε : 0 < ε)
    (ν : Measure X) (image : Set X) (q : X → ℝ≥0∞)
    (hbudget :
      (∫ w in (euclideanRankSelectedProductDerivativeEquiv data.forward
          (hclean.1.of_le (by norm_num)) x) ⁻¹' C,
        |(fderiv ℝ (fun v =>
            euclideanRankSelectedProductCoordinateLocalInverse data.forward
              (hclean.1.of_le (by norm_num)) x
              ((euclideanRankSelectedProductDerivativeEquiv data.forward
                (hclean.1.of_le (by norm_num)) x) v)) w).det| *
          ((prior.normalizingConstant * data.gaussianWeight
            (euclideanRankSelectedProductCoordinateLocalInverse data.forward
              (hclean.1.of_le (by norm_num)) x
              ((euclideanRankSelectedProductDerivativeEquiv data.forward
                (hclean.1.of_le (by norm_num)) x) w))) *
            residualGaussianLikelihood data ε
              (euclideanRankSelectedProductCoordinateLocalInverse data.forward
                (hclean.1.of_le (by norm_num)) x
                ((euclideanRankSelectedProductDerivativeEquiv data.forward
                  (hclean.1.of_le (by norm_num)) x) w)))) +
        Real.exp (-(Classical.choose hnonescape ^ 2 / (2 * ε ^ 2))) ≤
          (c * ε ^ rank) * (∫⁻ y, q y ∂ν.restrict image).toReal)
    (hphysical : (∫⁻ y, q y ∂ν.restrict image) ≠ ∞)
    (hfloor : c * ε ^ rank ≤
      ∫ z, residualGaussianLikelihood data ε z ∂μ) :
    residualPosteriorMeasure data μ ε
      (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n) ≤
        ∫⁻ y, q y ∂ν.restrict image := by
  have hraw := literalPromotedCell_likelihood_le_scaled_physical_image
    data hclean howner hnonescape hne μ prior x C hC htarget hagree
    hc1 himage n hgap rank ε c hε ν image q hbudget
  exact literalPosterior_cell_mass_le_physical_image_integral
    data hclean howner hnonescape hne μ n rank ε c hε ν image q
    hphysical hfloor hraw

end
end VPSP.P2N3LiteralCellCOVGapComposition20260926

#print axioms VPSP.P2N3LiteralCellCOVGapComposition20260926.literalPromotedCell_likelihood_le_liveCOV_add_gap
#print axioms VPSP.P2N3LiteralCellCOVGapComposition20260926.literalPromotedCell_likelihood_le_scaled_physical_image

#print axioms VPSP.P2N3LiteralCellCOVGapComposition20260926.literalPosterior_cell_mass_le_physical_image_of_COV_gap
