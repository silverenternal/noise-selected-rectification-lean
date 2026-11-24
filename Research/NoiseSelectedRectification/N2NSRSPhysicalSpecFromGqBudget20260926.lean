import Research.NoiseSelectedRectification.N2OwnerBudgetCOVCellBound20260926
import Research.NoiseSelectedRectification.N2DisjointOwnerFiberGqMeasureBridge20260926
import Research.NoiseSelectedRectification.P2NSRSNormalToPhysicalSpecAdapter20260925
import Research.NoiseSelectedRectification.P2NSRSCanonicalPhysicalRegion
import Research.NoiseSelectedRectification.N2PhysicalSpecCellBoundFromOwnerFibre20260926

/-!
# Conditional NSR physical `Spec` from the intrinsic `G_q` owner budget

This is the strongest caller currently available at the physical level.  The
intrinsic owner masses supply the finite common majorant sum through the
repeated-label fibre bridge.  The likelihood transport, pointwise physical
majorant, and per-cell epsilon estimate remain explicit caller hypotheses.
-/
namespace VPSP.N2NSRSPhysicalSpecFromGqBudget20260926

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
open VPSP.N2DisjointOwnerFiberGqMeasureBridge20260926
open VPSP.P2NSRSPhysicalMajorant
open VPSP.N2PhysicalSpecCellBoundFromOwnerFibre20260926
open VPSP.N2PhysicalSpecCellBoundFromDomination20260926

noncomputable section

/-- Construct the physical majorant `Spec` on the promoted stratum slices.
The only genuinely analytic inputs not supplied by the intrinsic owner budget
are `dominates` and `cellBound`; the budget itself proves `summable`. -/
def physicalSpec_of_gq_budget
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
    (hcellBound : ∀ ε, 0 < ε → ε < epsilonMax → ∀ n,
      ∫⁻ x, g ε x ∂(Measure.euclideanHausdorffMeasure k).restrict
        (nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne n) ≤
      profileScale ε *
        closedGridIntrinsicGqStratumMass q data hC2 stratumDim
          (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n)) :
    Spec (Measure.euclideanHausdorffMeasure k) data.zeroFibre g
      (fun n => closedGridIntrinsicGqStratumMass q data hC2 stratumDim
        (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n)) profileScale := by
  let cell : ℕ → Set (NSRSAmbient d) :=
    nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne
  let majorant : ℕ → NSRSAmbient d → ℝ≥0∞ := fun _ x =>
    ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hC2 x)
  have hsum : (∑' n, ∫⁻ x, majorant n x ∂
      (Measure.euclideanHausdorffMeasure k).restrict (cell n)) ≠ ∞ := by
    have hle := tsum_nearLevelCanonicalAllocatedStratumSlice_gq_lintegral_le_owner_tsum
      data hclean howner hnonescape hne q k hC2 stratumDim hdim
    have howner : (∑' alpha : ι,
        closedGridIntrinsicGqStratumMass q data hC2 stratumDim alpha) ≠ ∞ := hbudget
    apply ne_top_of_le_ne_top howner
    simpa [cell, majorant] using hle
  refine {
    epsilonMax := epsilonMax
    epsilonMax_pos := hepsilonMax_pos
    scale_pos := hscale_pos
    scale_finite := hscale_finite
    cell := cell
    majorant := majorant
    measurable_cell := ?_
    measurable_majorant := ?_
    pairwise_disjoint := ?_
    covers := ?_
    measurable_g := ?_
    dominates := ?_
    summable := hsum
    cellBound := ?_ }
  · intro n
    exact measurableSet_nearLevelCanonicalAllocatedStratumSlice
      data hclean howner hnonescape hne n
  · intro n
    exact (measurable_closedGridIntrinsicGqBudgetIntegrand q data hC2).aemeasurable
  · exact pairwiseDisjoint_nearLevelCanonicalAllocatedStratumSlice
      data hclean howner hnonescape hne
  · exact (zeroFibre_eq_iUnion_nearLevelCanonicalAllocatedStratumSlice
      data hclean howner hnonescape hne).symm
  · intro ε hε hsmall n
    simpa [cell] using hmeas_g ε hε hsmall n
  · intro ε hε hsmall n
    simpa [cell, majorant] using hdominates ε hε hsmall n
  · intro ε hε hsmall n
    simpa [cell] using hcellBound ε hε hsmall n

/-- The same physical `Spec` constructor with `cellBound` discharged by the
repeated-label owner-fibre budget.  The normalized a.e. domination remains an
explicit physical caller certificate; this theorem only removes the duplicate
per-cell integral premise. -/
def physicalSpec_of_gq_budget_of_normalized_domination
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
          ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hC2 x)) :
    Spec (Measure.euclideanHausdorffMeasure k) data.zeroFibre g
      (fun n => closedGridIntrinsicGqStratumMass q data hC2 stratumDim
        (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n)) profileScale := by
  refine physicalSpec_of_gq_budget data hclean howner hnonescape hne hC2
    stratumDim hdim hbudget hepsilonMax_pos hscale_pos hscale_finite hmeas_g
      hdominates ?_
  intro ε hε hsmall n
  let cell : ℕ → Set (NSRSAmbient d) :=
    nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne
  let majorant : ℕ → NSRSAmbient d → ℝ≥0∞ := fun _ x =>
    ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hC2 x)
  have hownerCell := cell_integral_le_owner_of_fibre_budget
    (μ := Measure.euclideanHausdorffMeasure k) (E := cell) (G := majorant)
    (label := nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne)
    (ownerMass := fun alpha => closedGridIntrinsicGqStratumMass q data hC2 stratumDim alpha)
    (hfibre := tsum_nearLevelCanonicalAllocatedStratumSlice_gq_lintegral_le_owner_mass
      data hclean howner hnonescape hne q k hC2 stratumDim hdim) n
  calc
    (∫⁻ x, g ε x ∂(Measure.euclideanHausdorffMeasure k).restrict (cell n)) ≤
        profileScale ε * (∫⁻ x, majorant n x ∂(Measure.euclideanHausdorffMeasure k).restrict (cell n)) :=
      lintegral_le_scale_mul_of_ae_div_le
        (ne_of_gt (hscale_pos ε hε hsmall)) (hscale_finite ε hε hsmall)
        (hdominates ε hε hsmall n)
    _ ≤ profileScale ε *
        closedGridIntrinsicGqStratumMass q data hC2 stratumDim
          (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n) :=
      mul_le_mul_right hownerCell _

end
end VPSP.N2NSRSPhysicalSpecFromGqBudget20260926

#print axioms VPSP.N2NSRSPhysicalSpecFromGqBudget20260926.physicalSpec_of_gq_budget
#print axioms VPSP.N2NSRSPhysicalSpecFromGqBudget20260926.physicalSpec_of_gq_budget_of_normalized_domination
