import Research.NoiseSelectedRectification.N2AffineCertifiedPhysicalCoefficient20260927
import Research.NoiseSelectedRectification.N2AffineGqVsActualEvidenceCoefficient20260927
import Research.NoiseSelectedRectification.N1CertifiedRadiusAnchoredAllocation20260925

/-!
# Affine common-frame physical coefficient charged to the literal owner `G_q`

The affine branch has an exact common product frame.  Its normalized physical
zero-fibre coefficients form a probability mass, while the literal closed-grid
owner budget is explicitly `4 * sqrt (2*pi)`.  This gives a small but genuine
finite-head owner-charge bridge: every finite physical head is bounded by the
same literal owner budget.  It is deliberately affine-specific and does not
identify the full finite-noise likelihood with the intrinsic `G_q` field.
-/

namespace VPSP.N2AffineCommonFrameOwnerGqFiniteHead20260927

open Set MeasureTheory
open scoped ENNReal BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N1CertifiedRadiusAnchoredAllocation20260925
open VPSP.N2AffineCertifiedPhysicalCoefficient20260927
open VPSP.N2AffineGqVsActualEvidenceCoefficient20260927

noncomputable section

abbrev Allocation := CertifiedRadiusAnchoredSliceAllocation
  affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility

/-- Every finite physical coefficient head is bounded by the total physical
coefficient, hence by the literal affine owner `G_q` budget. -/
theorem affine_finset_physical_coefficient_le_ownerGq_budget
    (A : Allocation) (s : Finset ℕ) :
    (∑ i ∈ s, affineCertifiedPhysicalCoefficient A i) ≤
      ENNReal.ofReal (4 * Real.sqrt (2 * Real.pi)) := by
  have hhead : (∑ i ∈ s, affineCertifiedPhysicalCoefficient A i) ≤
      ∑' i, affineCertifiedPhysicalCoefficient A i := by
    exact ENNReal.sum_le_tsum s
  rw [tsum_affineCertifiedPhysicalCoefficient_eq_one] at hhead
  have hbudget : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (4 * Real.sqrt (2 * Real.pi)) := by
    have hreal : (1 : ℝ) ≤ 4 * Real.sqrt (2 * Real.pi) :=
      le_of_lt one_lt_affine_closedGridGq_zero_coefficient
    simpa using (ENNReal.ofReal_le_ofReal hreal)
  exact hhead.trans hbudget

/-- The same bridge in real-valued form, useful for finite-head normalized
likelihood coefficients. -/
theorem affine_finset_physical_coefficient_toReal_le_ownerGq_budget
    (A : Allocation) (s : Finset ℕ) :
    (∑ i ∈ s, (affineCertifiedPhysicalCoefficient A i).toReal) ≤
      4 * Real.sqrt (2 * Real.pi) := by
  have hhead : (∑ i ∈ s, (affineCertifiedPhysicalCoefficient A i).toReal) ≤
      (∑' i, (affineCertifiedPhysicalCoefficient A i).toReal) := by
    exact (hasSum_affineCertifiedPhysicalCoefficient_toReal_one A).summable.sum_le_tsum s
      (fun i hi => ENNReal.toReal_nonneg)
  have hsum := hasSum_affineCertifiedPhysicalCoefficient_toReal_one A
  rw [hsum.tsum_eq] at hhead
  exact hhead.trans (le_of_lt one_lt_affine_closedGridGq_zero_coefficient)

end
end VPSP.N2AffineCommonFrameOwnerGqFiniteHead20260927

#print axioms VPSP.N2AffineCommonFrameOwnerGqFiniteHead20260927.affine_finset_physical_coefficient_le_ownerGq_budget
#print axioms VPSP.N2AffineCommonFrameOwnerGqFiniteHead20260927.affine_finset_physical_coefficient_toReal_le_ownerGq_budget
