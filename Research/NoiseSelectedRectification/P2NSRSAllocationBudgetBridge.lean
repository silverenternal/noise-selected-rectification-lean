import Research.NoiseSelectedRectification.P2RescaledGaussianCellBudget
import Research.NoiseSelectedRectification.P2NSRSNearLevelPhysicalAllocation

namespace VPSP.P2NSRSAllocationBudgetBridge
open MeasureTheory Set
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCanonicalPhysicalRegion
noncomputable section

theorem allocatedCell_integral_le_rescaled_intrinsic_budget
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (mu : Measure (NSRSAmbient d))
    (g0 gq rho : NSRSAmbient d → ℝ) (q : ℕ) (c epsilon : ℝ)
    (hrho_measurable : Measurable rho)
    (hcell_localized : ∀ n, nearLevelCanonicalAllocatedCell data hclean howner
      hnonescape hne n ⊆ P1SmallRadiusIncidenceBudget.smallRadiusSet rho c epsilon)
    (hg0_measurable : AEStronglyMeasurable g0 mu)
    (hg0_integrable : Integrable g0 mu)
    (hc : 0 ≤ c) (hepsilon : 0 ≤ epsilon)
    (hg0_nonneg : ∀ᵐ x ∂mu, 0 ≤ g0 x)
    (hrho_nonneg : ∀ᵐ x ∂mu, 0 ≤ rho x)
    (hgq_nonneg : ∀ᵐ x ∂mu, 0 ≤ gq x)
    (hgq_integrable : Integrable gq mu)
    (hbase_le : ∀ᵐ x ∂mu, g0 x ≤ rho x ^ q * gq x) (n : ℕ) :
    ∫ x in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
      g0 x ∂mu ≤ (c * epsilon) ^ q * ∫ x, gq x ∂mu := by
  apply VPSP.P2RescaledGaussianCellBudget.integralOn_cell_le_rescaled_intrinsic_budget
    mu (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n)
    g0 gq rho q c epsilon
  · exact measurableSet_nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n
  · exact hrho_measurable
  · exact hcell_localized n
  · exact hg0_measurable
  · exact hg0_integrable
  · exact hc
  · exact hepsilon
  · exact hg0_nonneg
  · exact hrho_nonneg
  · exact hgq_nonneg
  · exact hgq_integrable
  · exact hbase_le

#print axioms allocatedCell_integral_le_rescaled_intrinsic_budget
end
end VPSP.P2NSRSAllocationBudgetBridge
