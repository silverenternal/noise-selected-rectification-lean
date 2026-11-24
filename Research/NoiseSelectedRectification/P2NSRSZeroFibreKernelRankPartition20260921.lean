import Research.NoiseSelectedRectification.P2NSRSCountableVariableActualZeroSliceCommonRank

/-!
# Kernel-rank partition of the literal NSR-S zero fibre

The basic NSR-S clean-chart and local-ownership assumptions impose no common
normal rank across distinct literal strata.  This module records the exact
replacement available without adding such a hypothesis: the literal fibre is
disjointly partitioned by the intrinsic tangent-kernel dimension.  On a
constant-normal-rank fibre, the common Hausdorff dimension used by the refined
area reassembly is therefore derived, rather than supplied separately.
-/

namespace VPSP.P2NSRSZeroFibreKernelRankPartition20260921

open Set
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSCountableVariableActualZeroSliceCommonRank

noncomputable section

/-- The literal zero-fibre portion with tangent-kernel dimension `n`.  This
is an intrinsic derivative predicate; it makes no measurability claim. -/
def zeroFibreKernelRankPiece {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (n : ℕ) : Set (NSRSAmbient d) :=
  {z | z ∈ data.zeroFibre ∧
    Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward z) z).toLinearMap.ker = n}

/-- Different tangent-kernel dimensions give disjoint literal fibre pieces. -/
theorem pairwiseDisjoint_zeroFibreKernelRankPiece
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) :
    Pairwise (Function.onFun Disjoint (zeroFibreKernelRankPiece data)) := by
  intro i j hij
  refine Set.disjoint_left.2 ?_
  intro z hzi hzj
  exact hij (hzi.2.symm.trans hzj.2)

/-- The rank pieces cover precisely the literal zero fibre.  This is purely
set-theoretic and does not assert that the pieces are Borel; a variable-rank
area reassembly needs that additional regularity or an equivalent measurable
stratification certificate. -/
theorem iUnion_zeroFibreKernelRankPiece
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) :
    ⋃ n, zeroFibreKernelRankPiece data n = data.zeroFibre := by
  ext z
  constructor
  · intro hz
    rcases Set.mem_iUnion.mp hz with ⟨n, hn⟩
    exact hn.1
  · intro hz
    let n := Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward z) z).toLinearMap.ker
    exact Set.mem_iUnion.mpr ⟨n, hz, rfl⟩

/-- Membership in one partition piece supplies exactly the local Hausdorff
dimension needed for that piece's area formula. -/
theorem finrank_tangentKer_eq_of_mem_zeroFibreKernelRankPiece
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) {n : ℕ} {z : NSRSAmbient d}
    (hz : z ∈ zeroFibreKernelRankPiece data n) :
    Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward z) z).toLinearMap.ker = n :=
  hz.2

/-- A common actual derivative range rank on the whole literal fibre forces
one common tangent-kernel dimension.  The conclusion is existential because
it avoids choosing an artificial formula for that dimension; it is the kernel
rank at any actual fibre point. -/
theorem exists_common_tangentKer_dimension_of_common_normalRank
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (hne : data.zeroFibre.Nonempty) (q : ℕ)
    (hrank : ∀ z : data.zeroFibre, data.normalRank (z : NSRSAmbient d) = q) :
    ∃ n : ℕ, ∀ z : data.zeroFibre,
      Module.finrank ℝ
        (fderiv ℝ (derivativeRangeResidual data.forward (z : NSRSAmbient d))
          (z : NSRSAmbient d)).toLinearMap.ker = n := by
  rcases hne with ⟨z0, hz0⟩
  refine ⟨Module.finrank ℝ
    (fderiv ℝ (derivativeRangeResidual data.forward (z0 : NSRSAmbient d))
      (z0 : NSRSAmbient d)).toLinearMap.ker, ?_⟩
  intro z
  rw [ker_fderiv_derivativeRangeResidual_eq data.forward
    (hclean.1.of_le (by norm_num)) (z : NSRSAmbient d)]
  rw [ker_fderiv_derivativeRangeResidual_eq data.forward
    (hclean.1.of_le (by norm_num)) (z0 : NSRSAmbient d)]
  apply finrank_ker_eq_of_finrank_range_eq
  change Module.finrank ℝ (fderiv ℝ data.forward (z : NSRSAmbient d)).toLinearMap.range =
    Module.finrank ℝ (fderiv ℝ data.forward (z0 : NSRSAmbient d)).toLinearMap.range
  have hzrank : Module.finrank ℝ
      (fderiv ℝ data.forward (z : NSRSAmbient d)).toLinearMap.range = q := by
    simpa only [NSRSFibreSkeleton.normalRank] using hrank z
  have hz0rank : Module.finrank ℝ
      (fderiv ℝ data.forward (z0 : NSRSAmbient d)).toLinearMap.range = q := by
    simpa only [NSRSFibreSkeleton.normalRank] using hrank ⟨z0, hz0⟩
  exact hzrank.trans hz0rank.symm

end
end VPSP.P2NSRSZeroFibreKernelRankPartition20260921

#print axioms VPSP.P2NSRSZeroFibreKernelRankPartition20260921.pairwiseDisjoint_zeroFibreKernelRankPiece
#print axioms VPSP.P2NSRSZeroFibreKernelRankPartition20260921.iUnion_zeroFibreKernelRankPiece
#print axioms VPSP.P2NSRSZeroFibreKernelRankPartition20260921.finrank_tangentKer_eq_of_mem_zeroFibreKernelRankPiece
#print axioms VPSP.P2NSRSZeroFibreKernelRankPartition20260921.exists_common_tangentKer_dimension_of_common_normalRank
