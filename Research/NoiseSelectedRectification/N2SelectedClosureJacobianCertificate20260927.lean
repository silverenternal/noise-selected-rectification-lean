import Research.NoiseSelectedRectification.N2SelectedCellInverseJacobianLocalBound20260926

/-! The canonical square-chart determinant floor persists on the closure of
the *original allocated physical owner*. This rules out degeneration of the
full forward chart determinant at owner-boundary limits, but is not itself a
lower bound on the zero-section tangent area density. -/

namespace VPSP.N2SelectedClosureJacobianCertificate20260927

open Set Topology
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCanonicalCellCover VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSLocalCOVCell
open VPSP.P1RankSelectedProductChartRegularity
open VPSP.N2SelectedCellInverseJacobianLocalBound20260926

noncomputable section

/-- The original canonical source ball may meet its boundary in the closure
of a disjointified owner. Continuity extends its positive square Jacobian
floor to every such limiting physical point. -/
theorem selectedCellDeterminantFloor_le_forwardJacobian_on_ownerClosure
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    {z : NSRSAmbient d}
    (hz : z ∈ closure (nearLevelCanonicalAllocatedCell
      data hclean howner hnonescape hne n)) :
    selectedCellDeterminantFloor data hclean howner hnonescape hne n ≤
      |(localCOVCellDerivative data hclean
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)
        (nearLevelCanonicalAllocationTargetToAmbient data hclean howner hnonescape hne n)
        z).det| := by
  let α := nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n
  let x : data.stratum α := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let e := nearLevelCanonicalAllocationTargetToAmbient data hclean howner hnonescape hne n
  let D : NSRSAmbient d → ℝ := fun y => |(localCOVCellDerivative data hclean
    (x : NSRSAmbient d) e y).det|
  have hcont : Continuous D := by
    exact continuous_abs.comp
      (ContinuousLinearMap.continuous_det.comp
        ((contDiff_ambientizedRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) e).continuous_fderiv
            one_ne_zero))
  have hclosed : IsClosed {y | selectedCellDeterminantFloor data hclean howner
      hnonescape hne n ≤ D y} := isClosed_Ici.preimage hcont
  have hcell : nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ⊆
      {y | selectedCellDeterminantFloor data hclean howner hnonescape hne n ≤ D y} := by
    intro y hy
    change selectedCellDeterminantFloor data hclean howner hnonescape hne n ≤ D y
    have hsource := nearLevelCanonicalAllocatedCell_subset_canonicalSourceOfIndex
      data hclean howner hnonescape hne n hy
    have hs : y ∈ localCOVCellSource (x : NSRSAmbient d)
      (1 / ((reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner α x : ℝ) + 1)) := by
      simpa only [α, x, canonicalSourceOfIndex,
        reciprocalGridCanonicalOwnedCOVCellSource,
        nearLevelCanonicalAllocationIndex, nearLevelCanonicalAllocationLabel,
        nearLevelCanonicalAllocationBase] using hsource
    have hcert := reciprocalGridCanonicalOwnedCOVCell_spec data hclean howner α x
    simpa only [D, selectedCellDeterminantFloor, α, x, e,
      nearLevelCanonicalAllocationTargetToAmbient] using
      hcert.2.2.2.2.2.2.2.1 y hs
  exact (hclosed.closure_subset_iff.mpr hcell) hz

end
end VPSP.N2SelectedClosureJacobianCertificate20260927

#print axioms VPSP.N2SelectedClosureJacobianCertificate20260927.selectedCellDeterminantFloor_le_forwardJacobian_on_ownerClosure
