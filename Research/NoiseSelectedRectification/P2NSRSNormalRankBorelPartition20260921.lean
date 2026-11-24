import Research.NoiseSelectedRectification.P2NSRSCountableVariableActualZeroSliceCommonRank

/-!
# Borel normal-rank partition of the literal zero fibre

For a finite-dimensional `C¹` NSR-S forward map, derivative range ranks have
open superlevel sets.  Hence their exact levels, and their intersections with
the literal zero fibre, are Borel.  This supplies the measurable rank
stratification missing from a variable-dimension area assembly; it does not
by itself provide an area/coarea theorem joining dimensions.
-/

namespace VPSP.P2NSRSNormalRankBorelPartition20260921

open Set Topology
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSCountableVariableActualZeroSliceCommonRank

noncomputable section

/-- Exact actual derivative range-rank level. -/
def normalRankLevel {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (q : ℕ) : Set (NSRSAmbient d) :=
  {z | data.normalRank z = q}

/-- The literal zero-fibre portion at one actual normal rank. -/
def zeroFibreNormalRankPiece {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (q : ℕ) : Set (NSRSAmbient d) :=
  data.zeroFibre ∩ normalRankLevel data q

private theorem finrank_range_ge_iff_cardinal_rank_ge {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (z : NSRSAmbient d) (q : ℕ) :
    q ≤ Module.finrank ℝ (fderiv ℝ f z).toLinearMap.range ↔
      (q : Cardinal) ≤ (fderiv ℝ f z).toLinearMap.rank := by
  rw [← not_lt, ← not_lt]
  exact not_congr (FiniteDimensional.finrank_lt_iff_rank_lt)

/-- Finite-dimensional continuity makes every derivative-rank superlevel
open.  This is the rank-semicontinuity fact used below. -/
theorem isOpen_setOf_normalRank_ge
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hC1 : ContDiff ℝ 1 data.forward) (q : ℕ) :
    IsOpen {z : NSRSAmbient d | q ≤ data.normalRank z} := by
  have h := (isOpen_setOf_nat_le_rank q).preimage
    (hC1.continuous_fderiv (by norm_num))
  simpa only [Set.preimage_setOf_eq, NSRSFibreSkeleton.normalRank,
    finrank_range_ge_iff_cardinal_rank_ge] using h

/-- Exact normal-rank levels are Borel: rank `q` is rank at least `q` but not
rank at least `q + 1`. -/
theorem measurableSet_normalRankLevel
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hC1 : ContDiff ℝ 1 data.forward) (q : ℕ) :
    MeasurableSet (normalRankLevel data q) := by
  have hq := (isOpen_setOf_normalRank_ge data hC1 q).measurableSet
  have hq1 := (isOpen_setOf_normalRank_ge data hC1 (q + 1)).measurableSet
  have heq : normalRankLevel data q =
      {z : NSRSAmbient d | q ≤ data.normalRank z} \ {z | q + 1 ≤ data.normalRank z} := by
    ext z
    simp only [normalRankLevel, mem_setOf_eq, mem_sdiff]
    omega
  rw [heq]
  exact hq.diff hq1

/-- Each zero-fibre normal-rank piece is Borel under the NSR-S `C²` clean
assumption (only its `C¹` consequence is used). -/
theorem measurableSet_zeroFibreNormalRankPiece
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hclean : HasCleanStratumCompatibility data) (q : ℕ) :
    MeasurableSet (zeroFibreNormalRankPiece data q) := by
  have hzero : MeasurableSet data.zeroFibre := by
    rw [NSRSFibreSkeleton.zeroFibre_eq_iUnion]
    exact MeasurableSet.iUnion fun alpha => data.stratum_measurable alpha
  exact hzero.inter (measurableSet_normalRankLevel data
    (hclean.1.of_le (by norm_num)) q)

/-- The Borel rank pieces form a pairwise-disjoint countable partition of the
literal zero fibre. -/
theorem pairwiseDisjoint_zeroFibreNormalRankPiece
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) :
    Pairwise (Function.onFun Disjoint (zeroFibreNormalRankPiece data)) := by
  intro i j hij
  refine Set.disjoint_left.2 ?_
  intro z hzi hzj
  exact hij (hzi.2.symm.trans hzj.2)

theorem iUnion_zeroFibreNormalRankPiece
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) :
    ⋃ q, zeroFibreNormalRankPiece data q = data.zeroFibre := by
  ext z
  constructor
  · intro hz
    rcases Set.mem_iUnion.mp hz with ⟨q, hq⟩
    exact hq.1
  · intro hz
    exact Set.mem_iUnion.mpr ⟨data.normalRank z, hz, rfl⟩

/-- Equal actual normal rank forces equal actual tangent-kernel dimensions in
one finite-dimensional source. -/
theorem finrank_tangentKer_eq_of_equal_normalRank
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hC1 : ContDiff ℝ 1 data.forward)
    {x y : NSRSAmbient d} (hrank : data.normalRank x = data.normalRank y) :
    Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker =
      Module.finrank ℝ
        (fderiv ℝ (derivativeRangeResidual data.forward y) y).toLinearMap.ker := by
  rw [ker_fderiv_derivativeRangeResidual_eq data.forward hC1 x]
  rw [ker_fderiv_derivativeRangeResidual_eq data.forward hC1 y]
  apply finrank_ker_eq_of_finrank_range_eq
  change Module.finrank ℝ (fderiv ℝ data.forward x).toLinearMap.range =
    Module.finrank ℝ (fderiv ℝ data.forward y).toLinearMap.range
  simpa only [NSRSFibreSkeleton.normalRank] using hrank

end
end VPSP.P2NSRSNormalRankBorelPartition20260921

#print axioms VPSP.P2NSRSNormalRankBorelPartition20260921.isOpen_setOf_normalRank_ge
#print axioms VPSP.P2NSRSNormalRankBorelPartition20260921.measurableSet_normalRankLevel
#print axioms VPSP.P2NSRSNormalRankBorelPartition20260921.measurableSet_zeroFibreNormalRankPiece
#print axioms VPSP.P2NSRSNormalRankBorelPartition20260921.pairwiseDisjoint_zeroFibreNormalRankPiece
#print axioms VPSP.P2NSRSNormalRankBorelPartition20260921.iUnion_zeroFibreNormalRankPiece
#print axioms VPSP.P2NSRSNormalRankBorelPartition20260921.finrank_tangentKer_eq_of_equal_normalRank
