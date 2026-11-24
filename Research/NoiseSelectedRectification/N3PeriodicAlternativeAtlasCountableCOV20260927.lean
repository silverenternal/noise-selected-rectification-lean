import Research.NoiseSelectedRectification.N2PeriodicEquivariantAlternativeAtlas20260927

/-! Countable source reassembly for the replacement periodic atlas. The sheet
uses its genuine normal-residual/tangent chart; each isolated branch uses the
full physical forward map. These are distinct target coordinates and are kept
as separate summands. No claim is made about the original canonical allocation. -/
namespace VPSP.N3PeriodicAlternativeAtlasCountableCOV20260927

open Set Metric MeasureTheory
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSFibreSkeleton
open VPSP.N1PeriodicExplicitNonlinearSheetCOV20260927
open VPSP.N2PeriodicEquivariantAlternativeAtlas20260927

noncomputable section

def rootPairCell (r : ℝ) (n : ℤ) : Set (ℝ × ℝ) :=
  pairToPlane ⁻¹' alternativeRootSource r n

def sheetPairCell : Set (ℝ × ℝ) := nonlinearSheetSource

def pairAtlas (r : ℝ) : Set (ℝ × ℝ) :=
  sheetPairCell ∪ ⋃ n : ℤ, rootPairCell r n

private theorem continuous_pairToPlane' : Continuous pairToPlane := by
  have h : pairToPlane = pairToPlaneLinear := by
    funext x
    exact (pairToPlaneLinear_apply x).symm
  rw [h]
  exact pairToPlaneLinear.continuous

theorem rootPairCell_isOpen (r : ℝ) (n : ℤ) :
    IsOpen (rootPairCell r n) :=
  Metric.isOpen_ball.preimage continuous_pairToPlane'

theorem sheetPairCell_isOpen : IsOpen sheetPairCell := nonlinearSheetSource_isOpen

theorem pairAtlas_isOpen (r : ℝ) : IsOpen (pairAtlas r) := by
  exact sheetPairCell_isOpen.union (isOpen_iUnion fun n => rootPairCell_isOpen r n)

theorem rootPairCell_pairwise_disjoint {r : ℝ} (hr : r ≤ 1 / 4) :
    Pairwise (Function.onFun Disjoint (rootPairCell r)) := by
  intro n m hnm
  change Disjoint (rootPairCell r n) (rootPairCell r m)
  rw [Set.disjoint_left]
  intro p hp hq
  exact Set.disjoint_left.mp (pairwise_disjoint_alternativeRootSource hr hnm) hp hq

theorem sheetPairCell_disjoint_rootPairCell
    {r : ℝ} (hr : r ≤ 1 / 4) (n : ℤ) :
    Disjoint sheetPairCell (rootPairCell r n) := by
  rw [Set.disjoint_left]
  intro p hp hq
  have hp' : pairToPlane p ∈ alternativeSheetSource := by
    change planeToPair (pairToPlane p) ∈ nonlinearSheetSource
    simpa only [planeToPair_pairToPlane] using (show p ∈ nonlinearSheetSource from hp)
  exact Set.disjoint_left.mp (alternativeSheetSource_disjoint_rootSource hr n) hp' hq

theorem sheetPairCell_disjoint_rootUnion
    {r : ℝ} (hr : r ≤ 1 / 4) :
    Disjoint sheetPairCell (⋃ n : ℤ, rootPairCell r n) := by
  rw [Set.disjoint_left]
  intro p hp hq
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hq
  exact Set.disjoint_left.mp (sheetPairCell_disjoint_rootPairCell hr n) hp hn

/-- The physical source measure of the replacement atlas decomposes into a
sheet integral and a summable countable family of isolated-root integrals.
No change of target coordinates is made in this source-side statement. -/
theorem pairAtlas_integral_decomposition
    {r : ℝ} (hr : r ≤ 1 / 4) (f : ℝ × ℝ → ℝ)
    (hf : IntegrableOn f (pairAtlas r) volume) :
    ∫ p in pairAtlas r, f p ∂volume =
      (∫ p in sheetPairCell, f p ∂volume) +
        ∑' n : ℤ, ∫ p in rootPairCell r n, f p ∂volume := by
  have hsheet : IntegrableOn f sheetPairCell volume := by
    apply hf.mono_set
    exact Set.subset_union_left
  have hroot : IntegrableOn f (⋃ n : ℤ, rootPairCell r n) volume := by
    apply hf.mono_set
    exact Set.subset_union_right
  change ∫ p in sheetPairCell ∪ ⋃ n : ℤ, rootPairCell r n, f p ∂volume = _
  rw [MeasureTheory.setIntegral_union
    (sheetPairCell_disjoint_rootUnion hr)
    (isOpen_iUnion fun n => rootPairCell_isOpen r n).measurableSet
    hsheet hroot]
  congr 1
  exact MeasureTheory.integral_iUnion
    (fun n => (rootPairCell_isOpen r n).measurableSet)
    (rootPairCell_pairwise_disjoint hr) hroot

/-- A genuinely countable root sum: the source integral is the sum of the
exact physical-output COV integrals on pairwise disjoint replacement cells.
The integrability hypothesis is explicit and concerns the full root union. -/
theorem rootBranch_countable_physical_COV
    {r : ℝ} (hr : r ≤ 1 / 4)
    (hCOV : ∀ (n : ℤ) (B : Set (ℝ × ℝ)), MeasurableSet B →
      B ⊆ rootPairCell r n → ∀ g : ℝ × ℝ → ℝ,
      (∫ w in periodicMixedForward '' B, g w ∂volume) =
        ∫ p in B, |(periodicMixedForwardDerivative p).det| *
          g (periodicMixedForward p) ∂volume)
    (g : ℝ × ℝ → ℝ)
    (hInt : IntegrableOn
      (fun p => |(periodicMixedForwardDerivative p).det| *
        g (periodicMixedForward p))
      (⋃ n : ℤ, rootPairCell r n) volume) :
    ∫ p in ⋃ n : ℤ, rootPairCell r n,
      |(periodicMixedForwardDerivative p).det| *
        g (periodicMixedForward p) ∂volume =
      ∑' n : ℤ, ∫ w in periodicMixedForward '' rootPairCell r n,
        g w ∂volume := by
  rw [MeasureTheory.integral_iUnion
    (fun n => (rootPairCell_isOpen r n).measurableSet)
    (rootPairCell_pairwise_disjoint hr) hInt]
  congr 1
  funext n
  exact (hCOV n (rootPairCell r n)
    (rootPairCell_isOpen r n).measurableSet (Set.Subset.rfl) g).symm

/-- The sheet contribution is an exact COV in actual normal residual plus
physical tangent coordinate, independent of how many isolated roots occur. -/
theorem sheetBranch_actual_normal_tangent_COV (g : ℝ × ℝ → ℝ) :
    ∫ w in nonlinearSheetChart '' sheetPairCell, g w ∂volume =
      ∫ p in sheetPairCell, (1 - 2 * p.2) * g (nonlinearSheetChart p) ∂volume := by
  exact nonlinearSheetChart_integralOn_image_eq_explicit sheetPairCell
    sheetPairCell_isOpen.measurableSet (Set.Subset.rfl) g

/-- The full physical forward map collapses the whole zero sheet, so a
single injective square COV chart on the entire sheet strip is impossible.
The normal/tangent chart above is the actual valid sheet coordinate. -/
theorem periodicMixedForward_not_injOn_sheetPairCell :
    ¬ Set.InjOn periodicMixedForward sheetPairCell := by
  intro h
  have hp : (0, 0) ∈ sheetPairCell := by
    change |(0 : ℝ)| < 1 / 2
    norm_num
  have hq : (1, 0) ∈ sheetPairCell := by
    change |(0 : ℝ)| < 1 / 2
    norm_num
  have heq : periodicMixedForward (0, 0) = periodicMixedForward (1, 0) := by
    simp [periodicMixedForward]
  have hpoints := h hp hq heq
  norm_num at hpoints

/-- One replacement atlas simultaneously has a uniform residual threshold,
exact sheet normal/tangent COV, and the countable real-output COV over all
isolated branches. The last identity is stated precisely for integrable
source pullbacks and makes no assertion about the original selected atlas. -/
theorem alternativeAtlas_nonescape_and_countable_COV :
    ∃ r δ : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧ 0 < δ ∧
      (∀ x : Plane, ‖periodicNSRSSkeleton.residual x‖ < δ →
        x ∈ alternativeSourceAtlas r) ∧
      (∀ g : ℝ × ℝ → ℝ,
        IntegrableOn
          (fun p => |(periodicMixedForwardDerivative p).det| *
            g (periodicMixedForward p))
          (⋃ n : ℤ, rootPairCell r n) volume →
        ∫ p in ⋃ n : ℤ, rootPairCell r n,
          |(periodicMixedForwardDerivative p).det| *
            g (periodicMixedForward p) ∂volume =
          ∑' n : ℤ, ∫ w in periodicMixedForward '' rootPairCell r n,
            g w ∂volume) := by
  obtain ⟨r0, δ0, hr0, hδ0, hcover0, hCOV0⟩ :=
    alternativeSourceAtlas_uniform_nonescape_and_physical_COV
  let r := min r0 (1 / 4)
  have hr : 0 < r := lt_min hr0 (by norm_num)
  have hrsmall : r ≤ 1 / 4 := min_le_right _ _
  have hsub : ∀ n : ℤ, rootPairCell r n ⊆ rootPairCell r0 n := by
    intro n p hp
    exact Metric.ball_subset_ball (min_le_left r0 (1 / 4)) hp
  obtain ⟨δ, hδ, hcover⟩ :=
    alternativeSourceAtlas_uniform_nonescape hr hrsmall
  refine ⟨r, δ, hr, hrsmall, hδ, hcover, ?_⟩
  intro g hInt
  apply rootBranch_countable_physical_COV hrsmall _ g hInt
  intro n B hB hBsub g'
  exact hCOV0 n B hB (Set.Subset.trans hBsub (hsub n)) g'

#print axioms rootBranch_countable_physical_COV
#print axioms sheetBranch_actual_normal_tangent_COV
#print axioms pairAtlas_integral_decomposition
#print axioms periodicMixedForward_not_injOn_sheetPairCell
#print axioms alternativeAtlas_nonescape_and_countable_COV

end
end VPSP.N3PeriodicAlternativeAtlasCountableCOV20260927
