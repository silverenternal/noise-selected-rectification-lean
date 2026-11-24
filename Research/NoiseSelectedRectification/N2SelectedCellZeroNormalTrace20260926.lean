import Research.NoiseSelectedRectification.N2SelectedCellProjectedGaussian20260926

/-! The literal zero fibre in the actual selected image is exactly the
frozen zero-normal-coordinate slice. This is a set identity, not a coarea
or area-measure identity. -/

namespace VPSP.N2SelectedCellZeroNormalTrace20260926

open Set
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCanonicalCellCover VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSLocalCOVCell VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.N2SelectedCellGapGeometry20260926
open VPSP.N2WithinCellAffineGap20260926
open VPSP.N2SelectedCellPhysicalInverseCOV20260926
open VPSP.N2SelectedCellProjectedGaussian20260926

noncomputable section

theorem selectedCell_forward_eq_target_iff_zeroNormalCoordinate
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    (w : NSRSAmbient d)
    (hw : w ∈ selectedCellChartImage data hclean howner hnonescape hne n) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    data.forward (selectedCellPhysicalInverse data hclean howner hnonescape hne n w) =
      data.target ↔
      (e w).fst = derivativeRangeProjection (fderiv ℝ data.forward x) data.target := by
  let α := nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n
  let x : data.stratum α := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let ψ := selectedCellPhysicalInverse data hclean howner hnonescape hne n
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)
  let chart := euclideanRankSelectedProductChart data.forward
    (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)
  have hphysical : ψ w ∈ nearLevelCanonicalAllocatedCell
      data hclean howner hnonescape hne n := by
    rw [← selectedCellPhysicalInverse_image_eq_cell data hclean howner hnonescape hne n]
    exact ⟨w, hw, rfl⟩
  have hsource := nearLevelCanonicalAllocatedCell_subset_canonicalSourceOfIndex
    data hclean howner hnonescape hne n hphysical
  have hs : ψ w ∈ localCOVCellSource (x : NSRSAmbient d)
      (1 / ((reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner α x : ℝ) + 1)) := by
    simpa only [α, x, canonicalSourceOfIndex,
      reciprocalGridCanonicalOwnedCOVCellSource,
      nearLevelCanonicalAllocationIndex, nearLevelCanonicalAllocationLabel,
      nearLevelCanonicalAllocationBase] using hsource
  obtain ⟨_, _, _, _, _, _, _, _, _, hslice, hrecog⟩ :=
    reciprocalGridCanonicalOwnedCOVCell_spec data hclean howner α x
  have hslice' : ψ w ∈ data.stratum α ↔
      derivativeRangeProjection (fderiv ℝ data.forward (x : NSRSAmbient d))
        (data.forward (ψ w)) =
      derivativeRangeProjection (fderiv ℝ data.forward (x : NSRSAmbient d))
        (data.forward (x : NSRSAmbient d)) := by
    have h := hslice (ψ w) hs
    simpa only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true,
      rankSelectedOrthogonalProductChart_fst] using h
  have hbase : data.forward (x : NSRSAmbient d) = data.target :=
    forward_eq_target_of_mem_stratum data α x.property
  rw [hbase] at hslice'
  have hq : e w ∈ chart.target :=
    selectedCell_euclideanCoordinate_mem_chart_target
      data hclean howner hnonescape hne n w hw
  have hψ : ψ w = chart.symm (e w) := by
    have he : e w = WithLp.toLp 2
        ((nearLevelCanonicalAllocationTargetToAmbient data hclean howner hnonescape hne n).symm w) := rfl
    rw [he]
    exact selectedCellPhysicalInverse_eq_euclideanChart_symm
      data hclean howner hnonescape hne n w
  have hfst := congrArg (fun p => p.fst) (chart.right_inv hq)
  change derivativeRangeProjection (fderiv ℝ data.forward (x : NSRSAmbient d))
    (data.forward (chart.symm (e w))) = (e w).fst at hfst
  rw [← hψ] at hfst
  change data.forward (ψ w) = data.target ↔ _
  exact (hrecog (ψ w) hs).trans (hslice'.trans (by rw [hfst]))

/-- The zero-fibre trace of one promoted cell becomes precisely its raw
product image cut by the single zero-normal hyperplane. -/
theorem selectedCell_rawProduct_zeroTrace_eq_zeroNormalSection
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    let L := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)
    let S := selectedCellChartImage data hclean howner hnonescape hne n
    L '' {w ∈ S | data.forward
      (selectedCellPhysicalInverse data hclean howner hnonescape hne n w) = data.target} =
      (L '' S) ∩
        ({derivativeRangeProjection (fderiv ℝ data.forward x) data.target} ×ˢ Set.univ) := by
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let L := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)
  let S := selectedCellChartImage data hclean howner hnonescape hne n
  ext p
  constructor
  · rintro ⟨w, ⟨hwS, hw0⟩, rfl⟩
    have hcoord := (selectedCell_forward_eq_target_iff_zeroNormalCoordinate
      data hclean howner hnonescape hne n w hwS).mp hw0
    refine ⟨⟨w, hwS, rfl⟩, ?_⟩
    change (L w).fst = derivativeRangeProjection (fderiv ℝ data.forward x)
      data.target ∧ True
    exact ⟨hcoord, trivial⟩
  · rintro ⟨⟨w, hwS, rfl⟩, hp⟩
    have hcoord : (e w).fst = derivativeRangeProjection
        (fderiv ℝ data.forward x) data.target := by
      exact hp.1
    refine ⟨w, ⟨hwS, ?_⟩, rfl⟩
    exact (selectedCell_forward_eq_target_iff_zeroNormalCoordinate
      data hclean howner hnonescape hne n w hwS).mpr hcoord

end
end VPSP.N2SelectedCellZeroNormalTrace20260926

#print axioms VPSP.N2SelectedCellZeroNormalTrace20260926.selectedCell_forward_eq_target_iff_zeroNormalCoordinate
#print axioms VPSP.N2SelectedCellZeroNormalTrace20260926.selectedCell_rawProduct_zeroTrace_eq_zeroNormalSection
