import Research.NoiseSelectedRectification.R2MovingProductSlabLowerBound

/-!
# Full-evidence rank floor from a moving product slab

The moving product-slab construction supplies a literal physical subset whose
actual compatible-Gaussian likelihood mass has normal-rank order.  This file
records the final monotonicity step to full evidence.  It is a local lower
bound only: it supplies no matching upper bound, uniformity across strata, or
posterior-selection statement.
-/

namespace VPSP.R2MovingProductSlabFullEvidence

open Set Filter Topology MeasureTheory
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression VPSP.P2NSRSPromotedComplementTail
open VPSP.R2MovingProductSlabLowerBound

noncomputable section

/-- A clean stratum point with a compatible Gaussian prior contributes a
normal-rank-order floor to the full physical evidence.  The witness is the
nonlinear image of a normal `epsilon`-ball times a fixed tangent ball, from
`R2MovingProductSlabLowerBound`; the passage here uses only nonnegativity and
fixed-noise integrability of the actual likelihood. -/
theorem exists_fullEvidence_ge_noise_pow_of_movingProductSlab
    {d m : Nat} {iota : Type*} [Countable iota]
    {data : NSRSFibreSkeleton d m iota} {mu : Measure (NSRSAmbient d)}
    [IsProbabilityMeasure mu]
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : iota) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    ∃ c : Real, 0 < c ∧ ∃ epsilon0 : Real, 0 < epsilon0 ∧
      ∀ epsilon : Real, 0 < epsilon → epsilon ≤ epsilon0 →
        c * epsilon ^ data.normalRank x ≤
          ∫ z, residualGaussianLikelihood data epsilon z ∂mu := by
  obtain ⟨s, hs, c, hc, hslab⟩ :=
    exists_movingProductSlab_actualGaussian_ge_noise_pow hclean howner prior alpha hx
  refine ⟨c, hc, s, hs, ?_⟩
  intro epsilon hepsilon hsmall
  have hint : Integrable (residualGaussianLikelihood data epsilon) mu := by
    rw [residualGaussianLikelihood_eq_energyGapLikelihood]
    exact VPSP.P1EnergyGapPosteriorTail.integrable_energyGapLikelihood mu
      (measurable_residualEnergy data hclean) (residualEnergy_nonneg data) hepsilon
  exact (hslab epsilon hepsilon hsmall).trans
    (setIntegral_le_integral hint (Eventually.of_forall fun _ => Real.exp_nonneg _))

end
end VPSP.R2MovingProductSlabFullEvidence

#print axioms VPSP.R2MovingProductSlabFullEvidence.exists_fullEvidence_ge_noise_pow_of_movingProductSlab
