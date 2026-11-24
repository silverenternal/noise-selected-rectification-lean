import Research.NoiseSelectedRectification.N2PeriodicSelectedSheetTailGeometry20260927
import Research.NoiseSelectedRectification.N2SelectedCellOffFibreWeightedMajorant20260926
import Research.NoiseSelectedRectification.P2NSRSPeriodicP1Calibration
import Research.NoiseSelectedRectification.N1BoundedTangentProjectionMultiplicity20260927

/-! A direct nonlinear physical Gaussian product charge for arbitrary
measurable subcells of the literal periodic sheet tube. -/

namespace VPSP.N1PeriodicSelectedSheetPhysicalCharge20260927

open Set MeasureTheory
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P1PeriodicMixedCodimensionRescaledSheet
open VPSP.N2SelectedCellOffFibreWeightedMajorant20260926
open VPSP.P2CompactCellGaussianScaling
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.N1BoundedTangentProjectionMultiplicity20260927
open VPSP.N1SummableOffFibrePhysicalCharge20260927
open VPSP.N2ActualSelectedTailPriorMass20260926

noncomputable section

/-- The true nonlinear periodic likelihood on the physical sheet is bounded
by a separable Gaussian with the correct rank-one normal scale. -/
theorem periodic_sheetDensity_le_separable
    {ε : ℝ} (hε : 0 < ε) {p : ℝ × ℝ}
    (hp : p ∈ periodicSheetTube) :
    periodicPosteriorDensity ε p ≤
      Real.exp (-(p.1 ^ 2) / 2) *
        Real.exp (-p.2 ^ 2 / (2 * (2 * ε) ^ 2)) := by
  let q : ℝ × ℝ := (p.1, p.2 / ε)
  have hq : q ∈ periodicSheetRescaledWindow ε := by
    change |ε * (p.2 / ε)| ≤ 1 / 2
    rw [mul_div_cancel₀ _ (ne_of_gt hε)]
    exact abs_le.mpr hp.2
  have h := (periodicSheetRescaledDensity_le_majorant hε q).2
  rw [periodicSheetRescaledDensity, Set.indicator_of_mem hq] at h
  change periodicPosteriorDensity ε (q.1, ε * q.2) ≤
    Real.exp (-(q.1 ^ 2) / 2) * Real.exp (-(q.2 ^ 2) / 8) at h
  dsimp [q] at h
  rw [mul_div_cancel₀ _ (ne_of_gt hε)] at h
  convert h using 1 <;> ring

/-- Any measurable physical subcell of the nonlinear periodic sheet has a
rank-one Gaussian charge over an externally certified tangent base. -/
theorem periodic_sheetSubcell_likelihood_le_tangentCharge
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S)
    (hSheet : S ⊆ periodicSheetTube)
    (B : Set ℝ) (hB : MeasurableSet B)
    (hbase : S ⊆ B ×ˢ Set.univ)
    {ε : ℝ} (hε : 0 < ε) :
    (∫ p in S, periodicPosteriorDensity ε p ∂volume) ≤
      (2 * ε) * (∫ y : ℝ, Real.exp (-(y ^ 2) / 2)) *
        (∫ s in B, Real.exp (-(s ^ 2) / 2)) := by
  let G : ℝ → ℝ := fun s => Real.exp (-(s ^ 2) / 2)
  let g : ℝ → ℝ := fun y => Real.exp (-(y ^ 2) / (2 * (2 * ε) ^ 2))
  have hG : Integrable G volume := by
    convert integrable_shiftedGaussian (A := ℝ) 0 (by norm_num : (0 : ℝ) < 1)
      using 1
    funext s
    simp only [G, sub_zero, Real.norm_eq_abs, sq_abs, one_pow]
    ring
  have hg : Integrable g volume := by
    convert integrable_shiftedGaussian (A := ℝ) 0 (by positivity : 0 < 2 * ε)
      using 1
    funext y
    simp only [g, sub_zero, Real.norm_eq_abs, sq_abs]
  have hprod : IntegrableOn (fun p : ℝ × ℝ => G p.1 * g p.2)
      (B ×ˢ Set.univ) volume := by
    have h := (hG.integrableOn (s := B)).mul_prod (hg.integrableOn (s := Set.univ))
    change Integrable (fun p : ℝ × ℝ => G p.1 * g p.2)
      ((volume : Measure (ℝ × ℝ)).restrict (B ×ˢ Set.univ))
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact h
  have hSprod : IntegrableOn (fun p : ℝ × ℝ => G p.1 * g p.2) S volume :=
    hprod.mono_set hbase
  have hF : IntegrableOn (periodicPosteriorDensity ε) S volume :=
    (integrable_periodicPosteriorDensity ε).integrableOn
  have hpoint : ∀ p ∈ S, periodicPosteriorDensity ε p ≤ G p.1 * g p.2 := by
    intro p hp
    exact periodic_sheetDensity_le_separable hε (hSheet hp)
  have hfirst := setIntegral_mono_on hF hSprod hS hpoint
  have hsecond : (∫ p in S, G p.1 * g p.2 ∂volume) ≤
      ∫ p in B ×ˢ Set.univ, G p.1 * g p.2 ∂volume := by
    apply setIntegral_mono_set hprod
    · exact Filter.Eventually.of_forall fun p =>
        mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
    · exact Filter.Eventually.of_forall hbase
  have hfactor : (∫ p in B ×ˢ Set.univ, G p.1 * g p.2 ∂volume) =
      (∫ s in B, G s) * (∫ y : ℝ, g y) := by
    simpa only [setIntegral_univ, Measure.volume_eq_prod] using
      (setIntegral_prod_mul G g B Set.univ
        (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))
  have hnormal := integral_shiftedGaussian_eq_noise_pow (A := ℝ) 0
    (by positivity : 0 < 2 * ε)
  have hgnormal : (∫ y : ℝ, g y) =
      (2 * ε) * ∫ y : ℝ, Real.exp (-(y ^ 2) / 2) := by
    simpa only [g, sub_zero, Real.norm_eq_abs, sq_abs, Module.finrank_self, pow_one]
      using hnormal
  calc
    (∫ p in S, periodicPosteriorDensity ε p ∂volume) ≤
        ∫ p in S, G p.1 * g p.2 ∂volume := hfirst
    _ ≤ ∫ p in B ×ˢ Set.univ, G p.1 * g p.2 ∂volume := hsecond
    _ = (∫ s in B, G s) * (∫ y : ℝ, g y) := hfactor
    _ = (2 * ε) * (∫ y : ℝ, Real.exp (-(y ^ 2) / 2)) *
        (∫ s in B, Real.exp (-(s ^ 2) / 2)) := by
      rw [hgnormal]
      ring

/-- The F-side estimate applies to the original canonical selected cell,
restricted to the actual physical sheet tube. The only remaining caller
premise is measurable tangent-base containment of that entire off-fibre
subcell. -/
theorem periodic_actualSelectedSheetCell_likelihood_le_tangentCharge
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (n : ℕ) (B : Set ℝ) (hB : MeasurableSet B)
    (hbase : pairToPlane ⁻¹'
      nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n ∩
          periodicSheetTube ⊆ B ×ˢ Set.univ)
    {ε : ℝ} (hε : 0 < ε) :
    (∫ p in pairToPlane ⁻¹'
      nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n ∩
          periodicSheetTube,
      periodicPosteriorDensity ε p ∂volume) ≤
      (2 * ε) * (∫ y : ℝ, Real.exp (-(y ^ 2) / 2)) *
        (∫ s in B, Real.exp (-(s ^ 2) / 2)) := by
  have hS : MeasurableSet
      (pairToPlane ⁻¹' nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n ∩
          periodicSheetTube) :=
    ((measurableSet_nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).preimage
        measurableEmbedding_pairToPlane.measurable).inter measurableSet_periodicSheetTube
  exact periodic_sheetSubcell_likelihood_le_tangentCharge _ hS inter_subset_right
    B hB hbase hε

end
end VPSP.N1PeriodicSelectedSheetPhysicalCharge20260927

#print axioms VPSP.N1PeriodicSelectedSheetPhysicalCharge20260927.periodic_sheetDensity_le_separable
#print axioms VPSP.N1PeriodicSelectedSheetPhysicalCharge20260927.periodic_sheetSubcell_likelihood_le_tangentCharge
#print axioms VPSP.N1PeriodicSelectedSheetPhysicalCharge20260927.periodic_actualSelectedSheetCell_likelihood_le_tangentCharge
