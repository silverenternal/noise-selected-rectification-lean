import Research.NoiseSelectedRectification.N2GenericTwoTermPhysicalAllocation20260927
import Research.NoiseSelectedRectification.N2PeriodicExplicitFullEvidenceSecondOrder20260927

/-! The explicit periodic physical Plane atlas satisfies the abstract
rank-one/rank-two assembly theorem. This does not identify it with the
canonical near-level selected allocation. -/

namespace VPSP.N2PeriodicGenericTwoTermInstance20260927

open Filter MeasureTheory Topology
open VPSP.N2GenericTwoTermPhysicalAllocation20260927
open VPSP.N2PeriodicExplicitFullEvidenceSecondOrder20260927
open VPSP.N2PeriodicExplicitSheetSecondOrderAtoms20260927
open VPSP.N2PeriodicExplicitIsolatedAggregateSecondOrder20260927
open VPSP.N2PeriodicExplicitCellwiseGaussianCoefficient20260927
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.P1PeriodicMixedCodimensionRescaledSheet

noncomputable section

theorem periodic_explicit_atlas_is_physical_twoTerm_instance :
    Tendsto (fun epsilon : ℝ =>
      (explicitFullGaussianEvidence epsilon -
        explicitFirstOrderEvidenceCoefficient * epsilon -
          isolatedSecondOrderTotalCoefficient * epsilon ^ 2) / epsilon ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hpartition : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      explicitFullGaussianEvidence epsilon =
        periodicExplicitGaussianCellMass epsilon 0 +
          explicitIsolatedUnionLikelihood epsilon +
            explicitCemeteryGaussianLikelihood epsilon := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact explicitFullGaussianEvidence_eq_threePieces hepsilon
  have hsheet : Tendsto (fun epsilon : ℝ =>
      (periodicExplicitGaussianCellMass epsilon 0 -
        explicitFirstOrderEvidenceCoefficient * epsilon) / epsilon ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [explicitFirstOrderEvidenceCoefficient, mul_comm]
      using periodicExplicitGaussianSheetCell_secondOrder_remainder_tendsto_zero
  have hisolated : Tendsto (fun epsilon : ℝ =>
      explicitIsolatedUnionLikelihood epsilon / epsilon ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 isolatedSecondOrderTotalCoefficient) := by
    simpa only [div_eq_mul_inv, mul_comm] using
      explicitIsolatedUnionLikelihood_secondOrder_tendsto
  have h := twoTerm_of_physical_partition 1
    explicitFullGaussianEvidence
    (fun epsilon => periodicExplicitGaussianCellMass epsilon 0)
    explicitIsolatedUnionLikelihood explicitCemeteryGaussianLikelihood
    explicitFirstOrderEvidenceCoefficient 0 isolatedSecondOrderTotalCoefficient
    hpartition (by simpa using hsheet) (by simpa using hisolated)
    (by simpa using explicitCemeteryGaussianLikelihood_secondOrder_tendsto_zero)
  simpa only [pow_one, one_add_one_eq_two, zero_add] using h

#print axioms VPSP.N2PeriodicGenericTwoTermInstance20260927.periodic_explicit_atlas_is_physical_twoTerm_instance

end
end VPSP.N2PeriodicGenericTwoTermInstance20260927
