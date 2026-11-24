import Research.NoiseSelectedRectification.N2FullImageGaussianGqSufficient20260927

/-! On an actual selected owner cell, the physical source is bounded by its
canonical source ball. A uniform positive lower bound for the zero-section
area Jacobian therefore supplies the reverse Gaussian/area estimate needed
to charge the positive full-image tangent Gaussian to intrinsic Gq. -/

namespace VPSP.N2SelectedReverseAreaFromJacobianFloor20260927

open Set Metric
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSCanonicalCellCover VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSLocalCOVCell
open VPSP.N2SelectedCellGlobalZeroNormalArea20260926
open VPSP.N2SelectedCellIntrinsicInverseGram20260926
open VPSP.N2SelectedZeroSectionIntrinsicGqDensity20260926

noncomputable section

/-- The inverse image of the literal selected zero section lies in a finite
physical norm ball. This uses the original selected owner, not a replacement
local chart or a hypothetical displaced point. -/
theorem exists_selectedZeroSection_physicalNormBound
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    ∃ R : ℝ, 0 ≤ R ∧
      ∀ t ∈ selectedZeroNormalSection data hclean howner hnonescape hne n,
        ‖selectedCellEuclideanInverse data hclean howner hnonescape hne n
          (WithLp.toLp 2 (p0.fst, t))‖ ≤ R := by
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let r : ℝ := 1 / ((reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner
    (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n)
    (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n) : ℝ) + 1)
  let cell := nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n
  let T := selectedZeroNormalSection data hclean howner hnonescape hne n
  let f := fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne n
    (WithLp.toLp 2 (p0.fst, t))
  have hsource : cell ⊆ ball x r := by
    simpa only [cell, x, r, canonicalSourceOfIndex,
      reciprocalGridCanonicalOwnedCOVCellSource, localCOVCellSource,
      nearLevelCanonicalAllocationIndex, nearLevelCanonicalAllocationLabel,
      nearLevelCanonicalAllocationBase] using
      (nearLevelCanonicalAllocatedCell_subset_canonicalSourceOfIndex
        data hclean howner hnonescape hne n)
  have hfimage : f '' T = cell ∩ data.zeroFibre := by
    simpa only [f, T, cell, p0, x] using
      (selectedZeroNormalSection_inverse_image_eq_physical_zero_cell
        data hclean howner hnonescape hne n)
  have hbounded : Bornology.IsBounded (f '' T) :=
    (isBounded_ball).subset (by
      rw [hfimage]
      exact (inter_subset_left).trans hsource)
  obtain ⟨R0, hR0⟩ := hbounded.subset_closedBall (0 : NSRSAmbient d)
  let R := max R0 0
  refine ⟨R, le_max_right _ _, ?_⟩
  intro t ht
  have hft : f t ∈ closedBall (0 : NSRSAmbient d) R0 := hR0 ⟨t, ht, rfl⟩
  have hnorm : ‖f t‖ ≤ R0 := by
    simpa [mem_closedBall, dist_zero_right] using hft
  exact hnorm.trans (le_max_left _ _)

/-- Once the genuine selected zero section has a positive Jacobian floor,
boundedness of its actual physical inverse gives the reverse comparison with
an explicit finite coefficient. -/
theorem exists_selectedZeroSection_reverseGaussian_of_areaFloor
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    {delta : ℝ} (hdelta : 0 < delta)
    (hfloor : ∀ t ∈ selectedZeroNormalSection data hclean howner hnonescape hne n,
      delta ≤ selectedZeroSectionAreaDensity data hclean howner hnonescape hne n t) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ t ∈ selectedZeroNormalSection data hclean howner hnonescape hne n,
        Real.exp (-‖t‖ ^ 2 / 4) ≤
          K * (selectedZeroSectionAreaDensity data hclean howner hnonescape hne n t *
            data.gaussianWeight (selectedCellEuclideanInverse data hclean howner hnonescape hne n
              (WithLp.toLp 2 (p0.fst, t)))) := by
  obtain ⟨R, hR, hbound⟩ :=
    exists_selectedZeroSection_physicalNormBound data hclean howner hnonescape hne n
  let K := Real.exp (R ^ 2 / 2) / delta
  have hK : 0 ≤ K := div_nonneg (Real.exp_pos _).le hdelta.le
  refine ⟨K, hK, ?_⟩
  intro t ht
  let z := selectedCellEuclideanInverse data hclean howner hnonescape hne n
    (WithLp.toLp 2 ((euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num))
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)).fst, t))
  have hz : ‖z‖ ≤ R := hbound t ht
  have hsq : ‖z‖ ^ 2 ≤ R ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hR).mpr hz
  have hW : Real.exp (-R ^ 2 / 2) ≤ data.gaussianWeight z := by
    unfold NSRSFibreSkeleton.gaussianWeight
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hJ : delta ≤ selectedZeroSectionAreaDensity data hclean howner hnonescape hne n t :=
    hfloor t ht
  have hnormal : Real.exp (-‖t‖ ^ 2 / 4) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖t‖])
  have hKdelta : K * delta * Real.exp (-R ^ 2 / 2) = 1 := by
    dsimp [K]
    field_simp
    rw [← Real.exp_add]
    rw [add_neg_cancel, Real.exp_zero]
  calc
    Real.exp (-‖t‖ ^ 2 / 4) ≤ 1 := hnormal
    _ = K * (delta * Real.exp (-R ^ 2 / 2)) := by rw [← mul_assoc, hKdelta]
    _ ≤ K * (selectedZeroSectionAreaDensity data hclean howner hnonescape hne n t *
        data.gaussianWeight z) := by
      apply mul_le_mul_of_nonneg_left _ hK
      exact mul_le_mul hJ hW (Real.exp_pos _).le (le_trans hdelta.le hJ)

end
end VPSP.N2SelectedReverseAreaFromJacobianFloor20260927

#print axioms VPSP.N2SelectedReverseAreaFromJacobianFloor20260927.exists_selectedZeroSection_physicalNormBound
#print axioms VPSP.N2SelectedReverseAreaFromJacobianFloor20260927.exists_selectedZeroSection_reverseGaussian_of_areaFloor
