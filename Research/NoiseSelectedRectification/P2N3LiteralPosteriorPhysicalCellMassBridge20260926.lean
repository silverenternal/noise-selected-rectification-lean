import Research.NoiseSelectedRectification.P2N3LiteralPosteriorHeadTail20260926

/-!
# Literal posterior cell mass versus a physical image integral

The bridge retains the actual finite-noise likelihood and full evidence.  Its
raw premise is the precise missing physical COV/image comparison, scaled by
an explicit positive evidence floor.  No abstract posterior law is used.
-/

namespace VPSP.P2N3LiteralPosteriorPhysicalCellMassBridge20260926

open MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSFiniteHeadPosteriorSuppression
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility
open VPSP.P2NSRSPromotedComplementTail
open scoped ENNReal

noncomputable section

/-- An actual likelihood-to-physical-image estimate at the *same promoted
cell*, combined with the genuine full-evidence floor, bounds the literal
posterior cell mass.  This is the exact normalisation step needed by
`literalPosterior_head_complement_le_physical_tail_add_cemetery`. -/
theorem literalPosterior_cell_mass_le_physical_image_integral
    {d m : ℕ} {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (μ : Measure (NSRSAmbient d)) [IsProbabilityMeasure μ]
    (n rank : ℕ) (ε c : ℝ) (hε : 0 < ε)
    (ν : Measure X) (image : Set X) (q : X → ℝ≥0∞)
    (hphysical : (∫⁻ y, q y ∂ν.restrict image) ≠ ∞)
    (hfloor : c * ε ^ rank ≤
      ∫ z, residualGaussianLikelihood data ε z ∂μ)
    (hraw : (∫ z in nearLevelCanonicalAllocatedCell data hclean howner
        hnonescape hne n, residualGaussianLikelihood data ε z ∂μ) ≤
      (c * ε ^ rank) * (∫⁻ y, q y ∂ν.restrict image).toReal) :
    residualPosteriorMeasure data μ ε
      (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n) ≤
        ∫⁻ y, q y ∂ν.restrict image := by
  let cell := nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n
  let P : ℝ≥0∞ := ∫⁻ y, q y ∂ν.restrict image
  have hZpos : 0 < ∫ z, residualGaussianLikelihood data ε z ∂μ := by
    simpa only [VPSP.P2NSRSPromotedComplementTail.residualGaussianLikelihood_eq_energyGapLikelihood,
      VPSP.P1EnergyGapPosteriorTail.energyGapEvidence] using
      residualEvidence_pos data hclean μ hε
  have hraw' : (∫ z in cell, residualGaussianLikelihood data ε z ∂μ) ≤
      (∫ z, residualGaussianLikelihood data ε z ∂μ) * P.toReal := by
    exact hraw.trans (mul_le_mul_of_nonneg_right hfloor ENNReal.toReal_nonneg)
  have hratio : (∫ z in cell, residualGaussianLikelihood data ε z ∂μ) /
      (∫ z, residualGaussianLikelihood data ε z ∂μ) ≤ P.toReal := by
    exact (div_le_iff₀ hZpos).2 (by simpa only [mul_comm] using hraw')
  letI : IsProbabilityMeasure (residualPosteriorMeasure data μ ε) :=
    residualPosteriorMeasure_isProbability data hclean μ hε
  have hpost : residualPosteriorMeasure data μ ε cell ≠ ∞ :=
    (measure_lt_top _ _).ne
  apply (ENNReal.toReal_le_toReal hpost hphysical).1
  rw [residualPosteriorMeasure_toReal_apply data hclean μ cell
      (measurableSet_nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n) hε]
  exact hratio

/-- Under an atomic prior at a point of a promoted cell, the genuine
finite-noise posterior charges that cell with mass one. In particular, if
the point is off the zero fibre, a zero-slice-only estimate cannot bound the
literal cell mass for all probability priors. -/
theorem literalPosterior_dirac_promoted_cell_mass_one
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (n : ℕ) (x : NSRSAmbient d)
    (hx : x ∈ nearLevelCanonicalAllocatedCell data hclean howner
      hnonescape hne n)
    (ε : ℝ) (hε : 0 < ε) :
    residualPosteriorMeasure data (Measure.dirac x) ε
      (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n) = 1 := by
  let cell := nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n
  letI : IsProbabilityMeasure (residualPosteriorMeasure data (Measure.dirac x) ε) :=
    residualPosteriorMeasure_isProbability data hclean (Measure.dirac x) hε
  have hcell : MeasurableSet cell :=
    measurableSet_nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n
  have hsource : Measure.dirac x cellᶜ = 0 := by
    have hxcell : x ∈ cell := hx
    simp [hxcell]
  have hpost : residualPosteriorMeasure data (Measure.dirac x) ε cellᶜ = 0 :=
    (withDensity_absolutelyContinuous _ _) hsource
  have hsum := measure_add_measure_compl (μ :=
    residualPosteriorMeasure data (Measure.dirac x) ε) hcell
  rw [hpost, measure_univ, add_zero] at hsum
  exact hsum

end
end VPSP.P2N3LiteralPosteriorPhysicalCellMassBridge20260926

#print axioms VPSP.P2N3LiteralPosteriorPhysicalCellMassBridge20260926.literalPosterior_cell_mass_le_physical_image_integral
#print axioms VPSP.P2N3LiteralPosteriorPhysicalCellMassBridge20260926.literalPosterior_dirac_promoted_cell_mass_one
