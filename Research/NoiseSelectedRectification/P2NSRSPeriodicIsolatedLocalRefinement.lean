import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionPhysicalAllocation
import Research.NoiseSelectedRectification.P2NSRSEuclideanProductCoordinate
import Research.NoiseSelectedRectification.P2NSRSPositiveWitnessOwnership

/-!
# Periodic isolated F-local refinement

Each explicit periodic isolated box contains a genuinely F-derived local
inverse-coordinate cell at its root.  This is a local compatibility fact;
it does not identify the P1 box with a canonical allocation cell or establish
a uniform radius across roots.
-/

namespace VPSP.P2NSRSPeriodicIsolatedLocalRefinement

open Filter Topology Set Metric
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSPositiveWitnessOwnership

noncomputable section

/-- At each periodic isolated root, a closed F-local inverse-coordinate ball
has image in the literal P1 isolated physical box. The radius is pointwise:
the result deliberately supplies neither a uniform root radius nor a global
countable allocation. -/
theorem exists_isolatedLocalInverse_closedBall_subset_explicitTube (n : ℤ) :
    let x : Plane := pairToPlane (periodicIsolatedPoint n)
    let hf : ContDiff ℝ 1 periodicNSRSSkeleton.forward :=
      contDiff_periodicPlaneForward.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse
      periodicNSRSSkeleton.forward hf x
    let p0 := euclideanRankSelectedProductCoordinate
      periodicNSRSSkeleton.forward hf x x
    ∃ r : ℝ, 0 < r ∧ Xi '' closedBall p0 r ⊆
      planeToPair ⁻¹' periodicIsolatedTube n := by
  let x : Plane := pairToPlane (periodicIsolatedPoint n)
  let hf : ContDiff ℝ 1 periodicNSRSSkeleton.forward :=
    contDiff_periodicPlaneForward.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse
    periodicNSRSSkeleton.forward hf x
  let p0 := euclideanRankSelectedProductCoordinate
    periodicNSRSSkeleton.forward hf x x
  have hstrict := hasStrictFDerivAt_euclideanRankSelectedProductCoordinate
    periodicNSRSSkeleton.forward hf x
  have hbase : Xi p0 = x := by
    exact hstrict.localInverse_apply_image
  have hcont : ContinuousAt Xi p0 := by
    exact hstrict.localInverse_continuousAt
  have hopen : IsOpen (planeToPair ⁻¹' periodicIsolatedTube n) := by
    exact (continuous_planeToPair.isOpen_preimage _
      (isOpen_Ioo.prod isOpen_Ioo))
  have hxmem : x ∈ planeToPair ⁻¹' periodicIsolatedTube n := by
    change planeToPair x ∈ periodicIsolatedTube n
    change periodicIsolatedPoint n ∈ periodicIsolatedTube n
    constructor
    · change (n : ℝ) ∈ Ioo ((n : ℝ) - 1 / 4) ((n : ℝ) + 1 / 4)
      constructor <;> linarith
    · change (1 : ℝ) ∈ Ioo (1 / 2 : ℝ) (3 / 2)
      norm_num
  have hXi_mem : Xi p0 ∈ planeToPair ⁻¹' periodicIsolatedTube n := by
    simpa only [hbase] using hxmem
  have hpre : Xi ⁻¹' (planeToPair ⁻¹' periodicIsolatedTube n) ∈ 𝓝 p0 :=
    hcont.preimage_mem_nhds (hopen.mem_nhds hXi_mem)
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨R / 2, by linarith, ?_⟩
  intro z hz
  rcases hz with ⟨q, hq, rfl⟩
  exact hball (closedBall_subset_ball (by linarith) hq)

end
end VPSP.P2NSRSPeriodicIsolatedLocalRefinement

#print axioms VPSP.P2NSRSPeriodicIsolatedLocalRefinement.exists_isolatedLocalInverse_closedBall_subset_explicitTube
