import Research.NoiseSelectedRectification.P2CompactCellGaussianScaling

namespace VPSP.P2LocalHigherRankCellVanishing

open Filter Topology MeasureTheory
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2CompactCellGaussianScaling

noncomputable section

/-- A literal positive-radius inverse cell at rank strictly greater than q
has vanishing epsilon^-q unnormalized likelihood mass. All local geometric
and mass-bound inputs are derived from the F-side certificates. -/
theorem exists_positiveRadius_rescaledCellMass_tendsto_zero
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    {q : ℕ} (hq : q < data.normalRank x) :
    ∃ r : ℝ, 0 < r ∧
      Tendsto (fun epsilon : ℝ =>
        (∫ z in (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x) ''
            Metric.closedBall (euclideanRankSelectedProductCoordinate data.forward
              (hclean.1.of_le (by norm_num)) x x) r,
            residualGaussianLikelihood data epsilon z ∂mu) / epsilon ^ q)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨r, hr, K, _hK, hmass⟩ :=
    exists_positiveRadius_actualCellMass_le_noise_pow_rank hclean howner prior alpha hx
  refine ⟨r, hr, ?_⟩
  have hid : Tendsto (fun epsilon : ℝ => epsilon) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hpositive : 0 < data.normalRank x - q := Nat.sub_pos_of_lt hq
  have hrate : Tendsto (fun epsilon : ℝ => K * epsilon ^ (data.normalRank x - q))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_pow (Nat.ne_of_gt hpositive), mul_zero] using
      (hid.pow (data.normalRank x - q)).const_mul K
  apply squeeze_zero' _ _ hrate
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    apply div_nonneg _ (pow_nonneg hepsilon.le _)
    exact integral_nonneg (fun _ => Real.exp_nonneg _)
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    calc
      _ ≤ (K * epsilon ^ data.normalRank x) / epsilon ^ q :=
        div_le_div_of_nonneg_right (hmass epsilon hepsilon) (pow_nonneg hepsilon.le _)
      _ = K * epsilon ^ (data.normalRank x - q) := by
        rw [pow_sub₀ epsilon hepsilon.ne' hq.le]
        ring

end
end VPSP.P2LocalHigherRankCellVanishing

#print axioms VPSP.P2LocalHigherRankCellVanishing.exists_positiveRadius_rescaledCellMass_tendsto_zero
