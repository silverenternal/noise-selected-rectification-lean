import Research.NoiseSelectedRectification.N2SelectedCellPhysicalInverseCOV20260926

/-! The canonical source certificate bounds the live inverse Jacobian on each
actual selected chart image. The constant depends on the selected cell. -/

namespace VPSP.N2SelectedCellInverseJacobianLocalBound20260926

open Set
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCanonicalCellCover
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.N2SelectedCellGapGeometry20260926
open VPSP.N2WithinCellAffineGap20260926
open VPSP.N2SelectedCellPhysicalInverseCOV20260926

noncomputable section

/-- The positive determinant floor attached to the canonical source ball of
the selected promoted cell. -/
def selectedCellDeterminantFloor
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) : ℝ :=
  1 / ((reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner
    (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n)
    (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n) : ℝ) + 1)

theorem selectedCellDeterminantFloor_pos
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    0 < selectedCellDeterminantFloor data hclean howner hnonescape hne n := by
  unfold selectedCellDeterminantFloor
  positivity

theorem selectedCellDeterminantFloor_le_forwardJacobian
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    (w : NSRSAmbient d)
    (hw : w ∈ selectedCellChartImage data hclean howner hnonescape hne n) :
    selectedCellDeterminantFloor data hclean howner hnonescape hne n ≤
      |(localCOVCellDerivative data hclean
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)
        (nearLevelCanonicalAllocationTargetToAmbient data hclean howner hnonescape hne n)
        (selectedCellPhysicalInverse data hclean howner hnonescape hne n w)).det| := by
  let α := nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n
  let x : data.stratum α := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  have hphysical : selectedCellPhysicalInverse data hclean howner hnonescape hne n w ∈
      nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n := by
    rw [← selectedCellPhysicalInverse_image_eq_cell data hclean howner hnonescape hne n]
    exact ⟨w, hw, rfl⟩
  have hsource := nearLevelCanonicalAllocatedCell_subset_canonicalSourceOfIndex
    data hclean howner hnonescape hne n hphysical
  have hcert := reciprocalGridCanonicalOwnedCOVCell_spec data hclean howner α x
  have hs : selectedCellPhysicalInverse data hclean howner hnonescape hne n w ∈
      localCOVCellSource (x : NSRSAmbient d)
        (1 / ((reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner α x : ℝ) + 1)) := by
    simpa only [α, x, canonicalSourceOfIndex,
      reciprocalGridCanonicalOwnedCOVCellSource,
      nearLevelCanonicalAllocationIndex, nearLevelCanonicalAllocationLabel,
      nearLevelCanonicalAllocationBase] using hsource
  simpa only [selectedCellDeterminantFloor, α, x,
    nearLevelCanonicalAllocationTargetToAmbient] using hcert.2.2.2.2.2.2.2.1 _ hs

/-- A true local bound on the actual selected inverse Jacobian. It has no
uniformity in the cell index. -/
theorem selectedCellInverseJacobian_le_floor_inv
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    (w : NSRSAmbient d)
    (hw : w ∈ selectedCellChartImage data hclean howner hnonescape hne n) :
    selectedCellInverseJacobian data hclean howner hnonescape hne n w ≤
      (selectedCellDeterminantFloor data hclean howner hnonescape hne n)⁻¹ := by
  let α := nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n
  let x : data.stratum α := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  have hphysical : selectedCellPhysicalInverse data hclean howner hnonescape hne n w ∈
      nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n := by
    rw [← selectedCellPhysicalInverse_image_eq_cell data hclean howner hnonescape hne n]
    exact ⟨w, hw, rfl⟩
  have hsource := nearLevelCanonicalAllocatedCell_subset_canonicalSourceOfIndex
    data hclean howner hnonescape hne n hphysical
  have hcert := reciprocalGridCanonicalOwnedCOVCell_spec data hclean howner α x
  have hfloor : selectedCellDeterminantFloor data hclean howner hnonescape hne n ≤
      |(localCOVCellDerivative data hclean (x : NSRSAmbient d)
        (nearLevelCanonicalAllocationTargetToAmbient data hclean howner hnonescape hne n)
        (selectedCellPhysicalInverse data hclean howner hnonescape hne n w)).det| := by
    have hs : selectedCellPhysicalInverse data hclean howner hnonescape hne n w ∈
        localCOVCellSource (x : NSRSAmbient d)
          (1 / ((reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner α x : ℝ) + 1)) := by
      simpa only [α, x, canonicalSourceOfIndex,
        reciprocalGridCanonicalOwnedCOVCellSource,
        nearLevelCanonicalAllocationIndex, nearLevelCanonicalAllocationLabel,
        nearLevelCanonicalAllocationBase] using hsource
    simpa only [selectedCellDeterminantFloor, α, x,
      nearLevelCanonicalAllocationTargetToAmbient] using hcert.2.2.2.2.2.2.2.1 _ hs
  simpa only [one_div, selectedCellInverseJacobian,
    selectedCellDeterminantFloor, α, x] using
    (one_div_le_one_div_of_le
      (selectedCellDeterminantFloor_pos data hclean howner hnonescape hne n) hfloor)

end
end VPSP.N2SelectedCellInverseJacobianLocalBound20260926

#print axioms VPSP.N2SelectedCellInverseJacobianLocalBound20260926.selectedCellInverseJacobian_le_floor_inv
#print axioms VPSP.N2SelectedCellInverseJacobianLocalBound20260926.selectedCellDeterminantFloor_le_forwardJacobian
