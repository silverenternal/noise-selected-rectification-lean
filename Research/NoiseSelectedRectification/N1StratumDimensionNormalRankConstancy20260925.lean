import Research.NoiseSelectedRectification.N1CertifiedAllocationExactPrincipalProducer20260925

/-! # Normal-rank constancy from the declared stratum dimensions -/
namespace VPSP.N1StratumDimensionNormalRankConstancy20260925

open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.N1CertifiedAllocationExactPrincipalProducer20260925

noncomputable section
variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- The global stratum-dimension compatibility already used by the exact
allocation forces the derivative normal rank to be constant on each literal
stratum. -/
theorem normalRank_eq_of_mem_same_stratum
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (stratumDim : ι → ℕ)
    (hdim : HasZeroFibreStratumDimensions data stratumDim)
    (alpha : ι) {x z : NSRSAmbient d}
    (hx : x ∈ data.stratum alpha) (hz : z ∈ data.stratum alpha) :
    data.normalRank z = data.normalRank x := by
  have hkx := hdim alpha x hx
  have hkz := hdim alpha z hz
  rw [ker_fderiv_derivativeRangeResidual_eq data.forward
      (hclean.1.of_le (by norm_num)) x] at hkx
  rw [ker_fderiv_derivativeRangeResidual_eq data.forward
      (hclean.1.of_le (by norm_num)) z] at hkz
  have hrx := LinearMap.finrank_range_add_finrank_ker
    (fderiv ℝ data.forward x).toLinearMap
  have hrz := LinearMap.finrank_range_add_finrank_ker
    (fderiv ℝ data.forward z).toLinearMap
  unfold NSRSFibreSkeleton.normalRank
  omega

end
end VPSP.N1StratumDimensionNormalRankConstancy20260925

#print axioms VPSP.N1StratumDimensionNormalRankConstancy20260925.normalRank_eq_of_mem_same_stratum
