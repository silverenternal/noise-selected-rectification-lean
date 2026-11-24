import Research.NoiseSelectedRectification.P2ConstantRankNormalGramContinuity
import Research.NoiseSelectedRectification.P2NSRSFrozenSliceKernel
import Research.NoiseSelectedRectification.P2NSRSOwnedLocalCOVCell

/-! Actual owned-slice normal-Gram continuity, with the radius, rank
certificate and coordinate ambientization all obtained from F-side geometry. -/
namespace VPSP.P2OwnedSliceNormalGramContinuity

open Filter Set Topology
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSFixedLevelSlice
open VPSP.P2NSRSFrozenSliceKernel
open VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P2ConstantRankNormalGramContinuity

noncomputable section

theorem exists_owned_inverseSlice_normalGram_continuous_ball
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    let base := (rankSelectedOrthogonalProductChart data.forward
      (hclean.1.of_le (by norm_num)) x x).2
    ∃ r : ℝ, 0 < r ∧
      (∀ u ∈ Metric.ball base r, inverseTangentSlice data hclean x u ∈ data.stratum alpha) ∧
      (∀ u ∈ Metric.ball base r,
        data.normalRank (inverseTangentSlice data hclean x u) = data.normalRank x) ∧
      ContinuousOn (fun u => data.normalGram (inverseTangentSlice data hclean x u))
        (Metric.ball base r) ∧
      ContinuousOn (fun u => (data.normalGram (inverseTangentSlice data hclean x u))⁻¹)
        (Metric.ball base r) := by
  dsimp only
  let base := (rankSelectedOrthogonalProductChart data.forward
    (hclean.1.of_le (by norm_num)) x x).2
  obtain ⟨rRank, hrRank, hRank⟩ := exists_owned_forward_finrank_range_eq_base_ball
    data hclean howner alpha hx (canonicalTargetToAmbient data hclean x)
  obtain ⟨rC1, hrC1, hC1⟩ := exists_owned_c1_inverseTangentSlice_ball
    data hclean howner alpha hx (canonicalTargetToAmbient data hclean x)
  have hsubRank : Metric.ball base (min rRank rC1) ⊆ Metric.ball base rRank :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hsubC1 : Metric.ball base (min rRank rC1) ⊆ Metric.ball base rC1 :=
    Metric.ball_subset_ball (min_le_right _ _)
  have hTau : ContinuousOn (inverseTangentSlice data hclean x)
      (Metric.ball base (min rRank rC1)) := by
    intro u hu
    exact (hC1 u (hsubC1 hu)).2.continuousAt.continuousWithinAt
  have hMaps : MapsTo (inverseTangentSlice data hclean x)
      (Metric.ball base (min rRank rC1)) {z | data.normalRank z = data.normalRank x} := by
    intro u hu
    exact hRank u (hsubRank hu)
  refine ⟨min rRank rC1, lt_min hrRank hrC1,
    (fun u hu => (hC1 u (hsubC1 hu)).1), hMaps, ?_, ?_⟩
  · exact (continuousOn_dataNormalGram_on_rank_locus data hclean (data.normalRank x)).comp hTau hMaps
  · exact (continuousOn_reciprocal_dataNormalGram_on_rank_locus data hclean (data.normalRank x)).comp hTau hMaps

end
end VPSP.P2OwnedSliceNormalGramContinuity

#print axioms VPSP.P2OwnedSliceNormalGramContinuity.exists_owned_inverseSlice_normalGram_continuous_ball
