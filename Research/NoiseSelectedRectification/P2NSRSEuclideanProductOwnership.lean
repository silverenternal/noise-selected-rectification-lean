import Research.NoiseSelectedRectification.P2NSRSInverseProductOwnership
import Research.NoiseSelectedRectification.P2NSRSEuclideanProductCoordinate

/-!
# Literal-stratum ownership in Euclidean product coordinates

This transports the existing NSR-S owned inverse-product region into the
explicit `WithLp 2` target.  The transport preserves the same source chart,
target validity and literal stratum criterion; it is not a new atlas.
-/

namespace VPSP.P2NSRSEuclideanProductOwnership

open Set
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSInverseProductOwnership
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSStratumOwnership

noncomputable section

/-- A literal NSR-S stratum has a chart-valid owned product region in the
Euclidean product coordinate.  Its target set is exactly the `WithLp 2`
image of the old max-norm product region; no equality of the two metrics is
assumed. -/
theorem exists_owned_euclideanProductRegion
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    ∃ r : ℝ, 0 < r ∧
      let rawRegion :=
        Metric.ball (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).1 r ×ˢ
        Metric.ball (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).2 r
      let euclideanRegion := WithLp.toLp 2 '' rawRegion
      euclideanRegion ⊆
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).target ∧
      ∀ q ∈ euclideanRegion,
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm q ∈ data.stratum alpha ↔
          q.fst = derivativeRangeProjection (fderiv ℝ data.forward x)
            (data.forward x) := by
  rcases exists_owned_inverseProductBall data hclean howner alpha hx with
    ⟨r, hr, htarget, hstratum⟩
  refine ⟨r, hr, ?_, ?_⟩
  · rintro q ⟨p, hp, rfl⟩
    rw [mem_euclideanRankSelectedProductChart_target_iff]
    simpa using htarget hp
  · rintro q ⟨p, hp, rfl⟩
    rw [euclideanRankSelectedProductChart_symm_apply]
    simpa using hstratum p hp

end

#print axioms VPSP.P2NSRSEuclideanProductOwnership.exists_owned_euclideanProductRegion
