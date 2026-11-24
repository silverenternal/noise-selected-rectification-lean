import Research.NoiseSelectedRectification.N2NearLevelCanonicalSubcellCOVAssembly20260926

/-!
# Exact normal-chart overlap of a promoted ambient cell

The promoted cell is a set of physical ambient points, while its canonical
COV theorem controls the image of that set under the local inverse chart.
We isolate the portion of the *same* promoted cell reached by that chart.
Its raw physical integral has an exact Jacobian representation; the only
unrepresented part is the explicit physical set difference.  Thus a later
normal-tube coverage argument has a precise geometric target.
-/

namespace VPSP.N2PromotedCellChartOverlapCOV20260926

open Set MeasureTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalCellCover VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSOwnedLocalCOVCell VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCanonicalBorelSubcellCOV

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

theorem promotedCell_chartOverlap_COV
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    (g : NSRSAmbient d → ℝ)
    (hg : IntegrableOn g
      (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n)) :
    let cell := nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    let chart := localCOVCellChart data hclean x (canonicalTargetToAmbient data hclean x)
    ∫ w in cell, g w =
      (∫ z in cell ∩ chart ⁻¹' cell,
        |(localCOVCellDerivative data hclean x
          (canonicalTargetToAmbient data hclean x) z).det| * g (chart z)) +
      ∫ w in cell \ (chart '' cell), g w := by
  dsimp only
  let cell := nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n
  let α := nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n
  let x : data.stratum α := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let chart := localCOVCellChart data hclean (x : NSRSAmbient d)
    (canonicalTargetToAmbient data hclean (x : NSRSAmbient d))
  let source := cell ∩ chart ⁻¹' cell
  have hcell : MeasurableSet cell :=
    measurableSet_nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n
  have hsource : MeasurableSet source :=
    hcell.inter ((localCOVCellChart_measurable data hclean (x : NSRSAmbient d)
      (canonicalTargetToAmbient data hclean (x : NSRSAmbient d))) hcell)
  have hcert : IsCanonicalOwnedCOVCell data hclean α x
      (1 / ((reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner α x : ℝ) + 1))
      (1 / ((reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner α x : ℝ) + 1)) :=
    reciprocalGridCanonicalOwnedCOVCell_spec data hclean howner α x
  have hsub : source ⊆ localCOVCellSource (x : NSRSAmbient d)
      (1 / ((reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner α x : ℝ) + 1)) := by
    intro z hz
    have hzcell : z ∈ cell := hz.1
    simpa only [cell, x, α, nearLevelCanonicalAllocationSource_eq_canonicalSourceOfIndex,
      nearLevelCanonicalAllocationIndex, nearLevelCanonicalAllocationLabel,
      nearLevelCanonicalAllocationBase, canonicalSourceOfIndex,
      reciprocalGridCanonicalOwnedCOVCellSource, localCOVCellSource] using
      (nearLevelCanonicalAllocatedCell_subset_canonicalSourceOfIndex
        data hclean howner hnonescape hne n hzcell)
  have himage : MeasurableSet (chart '' source) :=
    measurableSet_canonicalOwnedCOVCellChart_image_of_subset
      data hclean howner α x _ _ hcert hsource hsub
  have hcov : ∫ w in chart '' source, g w =
      ∫ z in source,
        |(localCOVCellDerivative data hclean (x : NSRSAmbient d)
          (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)) z).det| *
          g (chart z) :=
    integralOn_canonicalOwnedCOVCellChart_image_eq_integralOn_actualDerivative_of_subset
      data hclean howner α x _ _ hcert hsource hsub g
  have himage_eq : chart '' source = cell ∩ chart '' cell := by
    simpa only [source, Set.image_inter_preimage, Set.inter_comm]
  have hfullimage : MeasurableSet (chart '' cell) := by
    simpa only [chart, cell, x] using
      N2NearLevelCanonicalSubcellCOVAssembly20260926.measurableSet_nearLevelCanonicalAllocatedCell_chart_image
        data hclean howner hnonescape hne n
  have hIntOverlap : IntegrableOn g (cell ∩ chart '' cell) :=
    hg.mono_set (Set.inter_subset_left)
  have hIntRest : IntegrableOn g (cell \ chart '' cell) :=
    hg.mono_set Set.diff_subset
  have hdisj : Disjoint (cell ∩ chart '' cell) (cell \ chart '' cell) := by
    apply Set.disjoint_left.mpr
    intro z hz hrest
    exact hrest.2 hz.2
  have hsplit := setIntegral_union hdisj (hcell.diff hfullimage)
    hIntOverlap hIntRest
  rw [Set.inter_union_diff] at hsplit
  rw [← himage_eq, hcov] at hsplit
  exact hsplit

end
end VPSP.N2PromotedCellChartOverlapCOV20260926

#print axioms VPSP.N2PromotedCellChartOverlapCOV20260926.promotedCell_chartOverlap_COV
