import Research.NoiseSelectedRectification.N2NSRSPhysicalSpecFromGqBudget20260926
import Research.NoiseSelectedRectification.P2NSRSPhysicalMajorant

/-!
# N2 intrinsic-budget to common normalized-tail caller

This is a typed composition layer.  Once the physical likelihood is supplied
with the explicit normalized domination and measurability certificates, the
intrinsic repeated-label owner budget constructs the physical `Spec`; the
existing `Spec` theorem then supplies one finite head for all positive small
noise levels.  No image/coarea transport is inferred here.
-/
namespace VPSP.N2GqBudgetUniformTailCaller20260926

open Set MeasureTheory
open scoped ENNReal BigOperators
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSIntrinsicGqBudget
open VPSP.P2NSRSClosedGridTaylor
open VPSP.N2NSRSPhysicalSpecFromGqBudget20260926
open VPSP.P2NSRSPhysicalMajorant

noncomputable section

theorem exists_finset_uniform_normalized_tail_lt_of_gq_budget
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    {q k : ℕ} (hC2 : ContDiff ℝ 2 data.forward)
    (stratumDim : ι → ℕ) (hdim : ∀ alpha, stratumDim alpha = k)
    (hbudget : HasClosedGridIntrinsicGqBudget q data hC2 stratumDim)
    {g : ℝ → NSRSAmbient d → ℝ≥0∞}
    {profileScale : ℝ → ℝ≥0∞} {epsilonMax : ℝ}
    (hepsilonMax_pos : 0 < epsilonMax)
    (hscale_pos : ∀ ε, 0 < ε → ε < epsilonMax → 0 < profileScale ε)
    (hscale_finite : ∀ ε, 0 < ε → ε < epsilonMax → profileScale ε ≠ ∞)
    (hmeas_g : ∀ ε, 0 < ε → ε < epsilonMax → ∀ n,
      AEMeasurable (g ε) ((Measure.euclideanHausdorffMeasure k).restrict
        (nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne n)))
    (hdominates : ∀ ε, 0 < ε → ε < epsilonMax → ∀ n, ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure k).restrict
        (nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne n),
        g ε x / profileScale ε ≤
          ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hC2 x))
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ head : Finset ℕ, ∀ ε, 0 < ε → ε < epsilonMax →
      (∑' n : {n // n ∉ head},
        ∫⁻ x, g ε x / profileScale ε ∂
          (Measure.euclideanHausdorffMeasure k).restrict
            (nearLevelCanonicalAllocatedStratumSlice data hclean howner
              hnonescape hne n)) < δ := by
  let P := physicalSpec_of_gq_budget_of_normalized_domination
    data hclean howner hnonescape hne hC2 stratumDim hdim hbudget
    hepsilonMax_pos hscale_pos hscale_finite hmeas_g hdominates
  obtain ⟨head, hhead⟩ := exists_finset_uniform_normalized_tail_lt P
    (fun ε n => nearLevelCanonicalAllocatedStratumSlice data hclean howner
      hnonescape hne n)
    (fun ε hε hsmall n => Subset.rfl) hδ
  refine ⟨head, ?_⟩
  intro ε hε hsmall
  simpa [P] using hhead ε hε hsmall

end
end VPSP.N2GqBudgetUniformTailCaller20260926

#print axioms VPSP.N2GqBudgetUniformTailCaller20260926.exists_finset_uniform_normalized_tail_lt_of_gq_budget
