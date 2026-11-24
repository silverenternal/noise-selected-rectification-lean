import Research.NoiseSelectedRectification.P2NSRSCanonicalSliceCharge
import Research.NoiseSelectedRectification.P2NSRSCanonicalComplementSuppression

namespace VPSP.P2NSRSEmptySliceDomination

open MeasureTheory Set
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCanonicalSliceCharge VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSClosedGridTaylor

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]
  (data : NSRSFibreSkeleton d m ι)
  (hclean : HasCleanStratumCompatibility data)
  (howner : HasLocalStratumOwnership data)
  (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
  (hne : data.zeroFibre.Nonempty)

/-- Literal positive-noise Gaussian-weighted mass of the unchanged ambient
canonical allocation cell. Its zero-slice mass is a different measure. -/
def physicalCellMass (c epsilon : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ x in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
    ENNReal.ofReal (c * data.gaussianWeight x * residualGaussianLikelihood data epsilon x)

/-- Strict positivity of the actual Gaussian density detects ambient volume,
including for disjointified cells with no open interior. -/
theorem physicalCellMass_pos_iff_volume_pos (c epsilon : ℝ) (hc : 0 < c) (n : ℕ) :
    0 < physicalCellMass data hclean howner hnonescape hne c epsilon n ↔
      0 < volume (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n) := by
  let f : NSRSAmbient d → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (c * data.gaussianWeight x * residualGaussianLikelihood data epsilon x)
  have hf : Measurable f :=
    ((measurable_const.mul (measurable_gaussianWeight data)).mul
      (measurable_residualGaussianLikelihood data hclean epsilon)).ennreal_ofReal
  have hpos (x : NSRSAmbient d) : 0 < f x := by
    apply ENNReal.ofReal_pos.mpr
    exact mul_pos (mul_pos hc (Real.exp_pos _)) (Real.exp_pos _)
  have hs : Function.support f = univ := by
    ext x
    simp only [Function.mem_support, mem_univ, iff_true]
    exact ne_of_gt (hpos x)
  change 0 < ∫⁻ x in _, f x ↔ _
  rw [setLIntegral_pos_iff hf, hs, univ_inter]

/-- A positive-volume ambient cell with empty literal base slice cannot be
bounded by any multiple of its own intrinsic slice charge. -/
theorem no_ownSlice_domination_of_empty_slice
    (q : ℕ) (stratumDim : ι → ℕ) (c epsilon : ℝ) (hc : 0 < c)
    (n : ℕ)
    (hempty : nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne n = ∅)
    (hvolume : 0 < volume
      (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n))
    (K : ℝ≥0∞) :
    ¬ physicalCellMass data hclean howner hnonescape hne c epsilon n ≤
      K * ENNReal.ofReal (epsilon ^ q) *
        sliceCharge q data hclean howner hnonescape hne stratumDim n := by
  have hmass := (physicalCellMass_pos_iff_volume_pos
    data hclean howner hnonescape hne c epsilon hc n).2 hvolume
  have hcharge : sliceCharge q data hclean howner hnonescape hne stratumDim n = 0 := by
    simp [sliceCharge, hempty]
  simpa only [hcharge, mul_zero, not_le] using hmass

end
end VPSP.P2NSRSEmptySliceDomination

#print axioms VPSP.P2NSRSEmptySliceDomination.physicalCellMass_pos_iff_volume_pos
#print axioms VPSP.P2NSRSEmptySliceDomination.no_ownSlice_domination_of_empty_slice
