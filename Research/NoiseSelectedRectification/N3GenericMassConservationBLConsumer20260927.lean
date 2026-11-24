import Research.NoiseSelectedRectification.N2MassConservationFiniteHeadTail20260927
import Research.NoiseSelectedRectification.P2N3LiteralPosteriorHeadTail20260926

/-! Generic bounded-Lipschitz finite-head consumer for the literal selected
NSR-S allocation, conditional on full, fixed-cell, and HasSum limits. -/

namespace VPSP.N3GenericMassConservationBLConsumer20260927

open Set Filter Topology MeasureTheory
open scoped BigOperators
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSFiniteHeadRankSuppression
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P2N3LiteralPosteriorHeadTail20260926
open VPSP.P2BoundedLipschitzWeakTopology
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility
open VPSP.P1StratifiedActualPosteriorLaw
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.N2MassConservationFiniteHeadTail20260927

noncomputable section

/-- Exact full-minus-head identity for the original selected allocation. -/
theorem fullEvidence_sub_selectedHead_eq_complement
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (μ : Measure (NSRSAmbient d)) [IsProbabilityMeasure μ]
    (N : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ x : NSRSAmbient d, residualGaussianLikelihood data epsilon x ∂μ) -
      ∑ n ∈ Finset.range N,
        ∫ x in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
          residualGaussianLikelihood data epsilon x ∂μ =
      ∫ x in (headRegion data hclean howner hnonescape hne (Finset.range N))ᶜ,
        residualGaussianLikelihood data epsilon x ∂μ := by
  let f := residualGaussianLikelihood data epsilon
  let C := nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne
  let H := headRegion data hclean howner hnonescape hne (Finset.range N)
  have hf : Integrable f μ := by
    change Integrable (residualGaussianLikelihood data epsilon) μ
    rw [residualGaussianLikelihood_eq_energyGapLikelihood]
    exact VPSP.P1EnergyGapPosteriorTail.integrable_energyGapLikelihood μ
      (measurable_residualEnergy data hclean)
      (residualEnergy_nonneg data) hepsilon
  have hC : ∀ n, MeasurableSet (C n) :=
    measurableSet_nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne
  have hH : MeasurableSet H :=
    (Finset.range N).measurableSet_biUnion (fun n _ => hC n)
  have hhead : (∫ x in H, f x ∂μ) =
      ∑ n ∈ Finset.range N, ∫ x in C n, f x ∂μ := by
    change (∫ x in ⋃ n ∈ Finset.range N, C n, f x ∂μ) = _
    exact integral_biUnion_finset (Finset.range N) (fun n _ => hC n)
      (fun i _ j _ hij => pairwiseDisjoint_nearLevelCanonicalAllocatedCell
        data hclean howner hnonescape hne hij)
      (fun n _ => hf.integrableOn)
  have hsplit := (integral_add_compl hH hf).symm
  change (∫ x : NSRSAmbient d, f x ∂μ) =
    (∫ x in H, f x ∂μ) + ∫ x in Hᶜ, f x ∂μ at hsplit
  change (∫ x : NSRSAmbient d, f x ∂μ) -
      ∑ n ∈ Finset.range N, ∫ x in C n, f x ∂μ =
      ∫ x in Hᶜ, f x ∂μ
  rw [← hhead]
  linarith

/-- The three real limiting premises produce one original finite selected
head that works uniformly for every unit bounded-Lipschitz test. -/
theorem exists_eventual_selectedHead_uniformBL_error_lt_of_mass_conservation
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (μ : Measure (NSRSAmbient d)) [IsProbabilityMeasure μ]
    (q : ℕ) (charge : ℕ → ℝ) (L : ℝ) (hL : 0 < L)
    (hfull : Tendsto (fun epsilon : ℝ =>
      (∫ x : NSRSAmbient d, residualGaussianLikelihood data epsilon x ∂μ) /
        epsilon ^ q) (𝓝[>] (0 : ℝ)) (𝓝 L))
    (hcell : ∀ n : ℕ, Tendsto (fun epsilon : ℝ =>
      (∫ x in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
        residualGaussianLikelihood data epsilon x ∂μ) / epsilon ^ q)
      (𝓝[>] (0 : ℝ)) (𝓝 (charge n)))
    (hcharge : HasSum charge L)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∀ test : NSRSAmbient d → ℝ, IsUnitBoundedLipschitz test →
        dist (∫ x, test x ∂residualPosteriorMeasure data μ epsilon)
          (∑ n ∈ Finset.range N,
            ∫ x in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
              test x ∂residualPosteriorMeasure data μ epsilon) < η := by
  let full : ℝ → ℝ := fun epsilon =>
    (∫ x : NSRSAmbient d, residualGaussianLikelihood data epsilon x ∂μ) /
      epsilon ^ q
  let cell : ℕ → ℝ → ℝ := fun n epsilon =>
    (∫ x in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
      residualGaussianLikelihood data epsilon x ∂μ) / epsilon ^ q
  have hδ : 0 < η * L / 4 := by positivity
  obtain ⟨N, hhead⟩ := exists_eventual_finiteHead_error_lt_of_mass_conservation
    (𝓝[>] (0 : ℝ)) cell full charge L hfull hcell hcharge hδ
  have hfloor : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      L / 2 < full epsilon := by
    have hclose := (Metric.tendsto_nhds.mp hfull) (L / 2) (by linarith)
    filter_upwards [hclose] with epsilon heps
    rw [Real.dist_eq] at heps
    linarith [(abs_lt.mp heps).1]
  refine ⟨N, ?_⟩
  filter_upwards [hhead, hfloor, self_mem_nhdsWithin] with epsilon herror hfloorε hepsilon
  let H := headRegion data hclean howner hnonescape hne (Finset.range N)
  let rawFull := ∫ x : NSRSAmbient d, residualGaussianLikelihood data epsilon x ∂μ
  let rawComp := ∫ x in Hᶜ, residualGaussianLikelihood data epsilon x ∂μ
  have hsplit := fullEvidence_sub_selectedHead_eq_complement
    data hclean howner hnonescape hne μ N hepsilon
  have hcompnorm : full epsilon - ∑ n ∈ Finset.range N, cell n epsilon =
      rawComp / epsilon ^ q := by
    dsimp only [full, cell]
    rw [← Finset.sum_div, ← sub_div]
    exact congrArg (fun t : ℝ => t / epsilon ^ q) hsplit
  have hcompnonneg : 0 ≤ rawComp / epsilon ^ q :=
    div_nonneg (integral_nonneg fun _ => Real.exp_nonneg _) (pow_pos hepsilon _).le
  have hcompSmall : rawComp / epsilon ^ q < η * L / 4 := by
    rw [hcompnorm] at herror
    exact herror
  have hfloorPos : 0 < full epsilon := by linarith
  have hratio : rawComp / rawFull < η := by
    have hmul : η * (L / 2) < η * full epsilon :=
      mul_lt_mul_of_pos_left hfloorε hη
    have hnorm : (rawComp / epsilon ^ q) / full epsilon < η := by
      apply (div_lt_iff₀ hfloorPos).2
      linarith
    calc
      rawComp / rawFull = (rawComp / epsilon ^ q) / full epsilon := by
        dsimp only [full]
        exact (div_div_div_cancel_right₀ (pow_pos hepsilon q).ne' _ _).symm
      _ < η := hnorm
  intro test htest
  have hdist := dist_literalPosterior_head_le_normalized_complement_numerator
    data hclean howner hnonescape hne μ (Finset.range N) test htest hepsilon
  change dist _ _ ≤ rawComp / rawFull at hdist
  exact hdist.trans_lt hratio

end
end VPSP.N3GenericMassConservationBLConsumer20260927

#print axioms VPSP.N3GenericMassConservationBLConsumer20260927.fullEvidence_sub_selectedHead_eq_complement
#print axioms VPSP.N3GenericMassConservationBLConsumer20260927.exists_eventual_selectedHead_uniformBL_error_lt_of_mass_conservation
