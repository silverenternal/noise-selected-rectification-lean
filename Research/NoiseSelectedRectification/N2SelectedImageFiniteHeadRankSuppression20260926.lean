import Research.NoiseSelectedRectification.N2SelectedCellRankPowerFromCurvedImage20260926
import Research.NoiseSelectedRectification.P2NSRSFiniteHeadRankSuppression

/-! A finite-head rank suppression theorem derived from the actual selected
curved images, independent of the larger canonical-source mass bound. -/

namespace VPSP.N2SelectedImageFiniteHeadRankSuppression20260926

open Filter Topology MeasureTheory Set
open scoped BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCanonicalComplementSuppression VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSFiniteHeadRankSuppression
open VPSP.N2SelectedCellRankPowerFromCurvedImage20260926

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]
  (data : NSRSFibreSkeleton d m ι)
  (hclean : HasCleanStratumCompatibility data)
  (howner : HasLocalStratumOwnership data)
  (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
  (hne : data.zeroFibre.Nonempty)

/-- The literal finite union of selected cells inherits a rank-q power bound
from each cell's own curved inverse-chart image. -/
theorem exists_headRegion_mass_le_noise_pow_from_selected_image
    {μ : Measure (NSRSAmbient d)} (prior : GaussianPriorCompatibility data μ)
    (head : Finset ℕ) (q : ℕ)
    (hrank : ∀ n ∈ head, q ≤ baseRank data hclean howner hnonescape hne n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∫ z in headRegion data hclean howner hnonescape hne head,
        residualGaussianLikelihood data ε z ∂μ) ≤ K * ε ^ q := by
  classical
  choose K hK hbound using (fun n =>
    exists_selectedCell_likelihood_le_noise_pow_rank
      data hclean howner hnonescape hne n prior)
  refine ⟨∑ n ∈ head, K n, Finset.sum_nonneg (fun n _ => hK n), ?_⟩
  intro ε hε hε1
  rw [integral_headRegion_eq_sum data hclean howner hnonescape hne prior head ε]
  calc
    (∑ n ∈ head, ∫ z in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
        residualGaussianLikelihood data ε z ∂μ) ≤ ∑ n ∈ head, K n * ε ^ q := by
      apply Finset.sum_le_sum
      intro n hn
      exact (hbound n ε hε).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hε.le hε1 (hrank n hn)) (hK n))
    _ = (∑ n ∈ head, K n) * ε ^ q := by rw [Finset.sum_mul]

/-- A fixed finite head of actual selected cells of rank strictly above q
has negligible rank-q rescaled physical likelihood. -/
theorem tendsto_headRegion_mass_div_noise_pow_zero_from_selected_image
    {μ : Measure (NSRSAmbient d)} (prior : GaussianPriorCompatibility data μ)
    (head : Finset ℕ) (q : ℕ)
    (hrank : ∀ n ∈ head, q < baseRank data hclean howner hnonescape hne n) :
    Tendsto (fun ε : ℝ =>
      (∫ z in headRegion data hclean howner hnonescape hne head,
        residualGaussianLikelihood data ε z ∂μ) / ε ^ q)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨K, hK, hbound⟩ := exists_headRegion_mass_le_noise_pow_from_selected_image
    data hclean howner hnonescape hne prior head (q + 1) (fun n hn => hrank n hn)
  have hlimit : Tendsto (fun ε : ℝ => K * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hid.const_mul K
  apply squeeze_zero' ?_ ?_ hlimit
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact div_nonneg (integral_nonneg (fun z => Real.exp_nonneg _)) (pow_pos hε q).le
  · filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    calc
      (∫ z in headRegion data hclean howner hnonescape hne head,
          residualGaussianLikelihood data ε z ∂μ) / ε ^ q ≤ (K * ε ^ (q + 1)) / ε ^ q :=
        div_le_div_of_nonneg_right (hbound ε hε.1 hε.2) (pow_pos hε.1 q).le
      _ = K * ε := by rw [pow_succ]; field_simp [ne_of_gt hε.1]

end
end VPSP.N2SelectedImageFiniteHeadRankSuppression20260926

#print axioms VPSP.N2SelectedImageFiniteHeadRankSuppression20260926.exists_headRegion_mass_le_noise_pow_from_selected_image
#print axioms VPSP.N2SelectedImageFiniteHeadRankSuppression20260926.tendsto_headRegion_mass_div_noise_pow_zero_from_selected_image
