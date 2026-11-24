import Research.NoiseSelectedRectification.N1PeriodicSelectedSheetPhysicalCharge20260927

/-! Bounded weighted tangent overlap and the true nonlinear periodic
same-allocation sheet charge give a uniform selected-sheet tail. -/

namespace VPSP.N1PeriodicSelectedSheetOverlapTail20260927

open Set MeasureTheory Filter Topology
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.N1PeriodicSelectedSheetPhysicalCharge20260927
open VPSP.N1BoundedTangentProjectionMultiplicity20260927
open VPSP.N1SummableOffFibrePhysicalCharge20260927
open VPSP.N2ActualSelectedTailPriorMass20260926
open VPSP.P2CompactCellGaussianScaling
open VPSP.N2PeriodicSelectedSheetTailGeometry20260927

noncomputable section

attribute [local instance] Classical.propDecidable

def periodicSelectedSheetCell
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) : Set (ℝ × ℝ) :=
  pairToPlane ⁻¹' nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n ∩
      periodicSheetTube

theorem measurableSet_periodicSelectedSheetCell
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    MeasurableSet (periodicSelectedSheetCell hnonescape hne n) := by
  unfold periodicSelectedSheetCell
  exact ((measurableSet_nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).preimage
      measurableEmbedding_pairToPlane.measurable).inter measurableSet_periodicSheetTube

theorem pairwiseDisjoint_periodicSelectedSheetCell
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Pairwise (Function.onFun Disjoint (periodicSelectedSheetCell hnonescape hne)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro p hpi hpj
  have hdisj := pairwiseDisjoint_nearLevelCanonicalAllocatedCell
    periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne hij
  exact Set.disjoint_left.mp hdisj hpi.1 hpj.1

/-- The assembled sheet-tail set is literally the previous original
canonical selected physical tail intersected with the physical sheet. -/
theorem allocatedTail_periodicSelectedSheetCell_eq_originalTail_inter_sheet
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (N : ℕ) :
    allocatedTail (periodicSelectedSheetCell hnonescape hne) N =
      periodicSelectedPhysicalTail hnonescape hne N ∩ periodicSheetTube := by
  ext p
  simp only [allocatedTail, periodicSelectedPhysicalTail,
    periodicSelectedSheetCell, Set.mem_iUnion, Set.mem_inter_iff,
    Set.mem_preimage]
  constructor
  · rintro ⟨n, hn, hcell, hsheet⟩
    exact ⟨⟨n, hn, hcell⟩, hsheet⟩
  · rintro ⟨⟨n, hn, hcell⟩, hsheet⟩
    exact ⟨n, hn, hcell, hsheet⟩

theorem periodic_tangentGaussian_integrable :
    Integrable (fun s : ℝ => Real.exp (-(s ^ 2) / 2)) volume := by
  convert integrable_shiftedGaussian (A := ℝ) 0 (by norm_num : (0 : ℝ) < 1)
    using 1
  funext s
  simp only [sub_zero, Real.norm_eq_abs, sq_abs, one_pow]
  ring

theorem periodic_tangentGaussian_charge_eq_toReal (B : Set ℝ) :
    (∫ s in B, Real.exp (-(s ^ 2) / 2) ∂volume) =
      (∫⁻ s in B, ENNReal.ofReal (Real.exp (-(s ^ 2) / 2)) ∂volume).toReal := by
  exact integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun s => (Real.exp_nonneg _))
    ((periodic_tangentGaussian_integrable.integrableOn).aestronglyMeasurable)

/-- A single weighted overlap budget closes the countable sheet charge on
the *original* canonical selected cells. The base containment and overlap
budget are explicit geometric premises; the nonlinear physical local bound
and countable same-allocation reassembly are internal. -/
theorem exists_uniform_periodic_actualSelectedSheetTail_of_weighted_overlap
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (B : ℕ → Set ℝ) (hB : ∀ n, MeasurableSet (B n))
    (hbase : ∀ n, periodicSelectedSheetCell hnonescape hne n ⊆ B n ×ˢ Set.univ)
    (H : ℝ → ℝ≥0∞)
    (hmult : ∀ s,
      (∑' n, if s ∈ B n then (1 : ℝ≥0∞) else 0) ≤ H s)
    (hbudget : (∫⁻ s : ℝ,
      H s * ENNReal.ofReal (Real.exp (-(s ^ 2) / 2)) ∂volume) ≠ ∞)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ ε : ℝ, 0 < ε →
      (∫ p in allocatedTail (periodicSelectedSheetCell hnonescape hne) N,
        periodicPosteriorDensity ε p ∂volume) / ε < η := by
  let G : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (Real.exp (-(s ^ 2) / 2))
  let I : ℝ := ∫ y : ℝ, Real.exp (-(y ^ 2) / 2)
  let D : ℝ := 2 * I
  have hG : Measurable G := by
    dsimp [G]
    fun_prop
  have hK := summable_restricted_charge_toReal_of_weighted_overlap
    (volume : Measure ℝ) B hB G H hG hmult hbudget
  have hlocal : ∀ n ε, 0 < ε →
      (∫ p in periodicSelectedSheetCell hnonescape hne n,
        periodicPosteriorDensity ε p ∂volume) ≤
        (D * (∫⁻ s in B n, G s ∂volume).toReal) * ε ^ 1 := by
    intro n ε hε
    have h := periodic_actualSelectedSheetCell_likelihood_le_tangentCharge
      hnonescape hne n (B n) (hB n) (hbase n) hε
    have hcharge := periodic_tangentGaussian_charge_eq_toReal (B n)
    calc
      (∫ p in periodicSelectedSheetCell hnonescape hne n,
          periodicPosteriorDensity ε p ∂volume) ≤
        (2 * ε) * I * (∫ s in B n, Real.exp (-(s ^ 2) / 2)) := h
      _ = (D * (∫⁻ s in B n, G s ∂volume).toReal) * ε ^ 1 := by
        rw [hcharge]
        simp only [D, I, G, pow_one]
        ring
  have h := exists_uniform_tail_of_summable_cell_charge
    (volume : Measure (ℝ × ℝ)) (periodicSelectedSheetCell hnonescape hne)
    (measurableSet_periodicSelectedSheetCell hnonescape hne)
    (pairwiseDisjoint_periodicSelectedSheetCell hnonescape hne)
    (fun n => D * (∫⁻ s in B n, G s ∂volume).toReal)
    (hK.mul_left D) periodicPosteriorDensity
    (fun ε _ => integrable_periodicPosteriorDensity ε) 1 hlocal hη
  simpa only [pow_one] using h

/-- Same theorem stated on the pre-existing named periodic canonical tail,
with exactly the same physical region and no replacement allocation. -/
theorem exists_uniform_originalPeriodicSelectedSheetTail_of_weighted_overlap
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (B : ℕ → Set ℝ) (hB : ∀ n, MeasurableSet (B n))
    (hbase : ∀ n, periodicSelectedSheetCell hnonescape hne n ⊆ B n ×ˢ Set.univ)
    (H : ℝ → ℝ≥0∞)
    (hmult : ∀ s,
      (∑' n, if s ∈ B n then (1 : ℝ≥0∞) else 0) ≤ H s)
    (hbudget : (∫⁻ s : ℝ,
      H s * ENNReal.ofReal (Real.exp (-(s ^ 2) / 2)) ∂volume) ≠ ∞)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ ε : ℝ, 0 < ε →
      (∫ p in periodicSelectedPhysicalTail hnonescape hne N ∩ periodicSheetTube,
        periodicPosteriorDensity ε p ∂volume) / ε < η := by
  obtain ⟨N, hN⟩ := exists_uniform_periodic_actualSelectedSheetTail_of_weighted_overlap
    hnonescape hne B hB hbase H hmult hbudget hη
  refine ⟨N, ?_⟩
  simpa only [allocatedTail_periodicSelectedSheetCell_eq_originalTail_inter_sheet]
    using hN

end
end VPSP.N1PeriodicSelectedSheetOverlapTail20260927

#print axioms VPSP.N1PeriodicSelectedSheetOverlapTail20260927.pairwiseDisjoint_periodicSelectedSheetCell
#print axioms VPSP.N1PeriodicSelectedSheetOverlapTail20260927.allocatedTail_periodicSelectedSheetCell_eq_originalTail_inter_sheet
#print axioms VPSP.N1PeriodicSelectedSheetOverlapTail20260927.exists_uniform_periodic_actualSelectedSheetTail_of_weighted_overlap
#print axioms VPSP.N1PeriodicSelectedSheetOverlapTail20260927.exists_uniform_originalPeriodicSelectedSheetTail_of_weighted_overlap
