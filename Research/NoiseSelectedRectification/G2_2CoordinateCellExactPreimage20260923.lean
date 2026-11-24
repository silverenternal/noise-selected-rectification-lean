import Research.NoiseSelectedRectification.G2_2EuclideanCanonicalCoordinateTransition20260921

/-!
# Exact source-preimage identity for a refined Euclidean coordinate cell

The nonlinear product-disintegration interface requires a literal source-cell
preimage, not merely equality of images.  For the existing frozen
range/kernel coordinate transition this premise does hold: the transition is
injective and the canonical product subcell is its image of the Euclidean
coordinate cell.  This is a set theorem only; it does not supply the global
Jacobian/Radon--Nikodym pushforward required by that interface.
-/

namespace VPSP.G2_2CoordinateCellExactPreimage20260923

open Set
open VPSP.P1CleanStratumLocalGeometry VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSLocalCOVCell VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.G2_2EuclideanCanonicalCoordinateTransition20260921

noncomputable section

/-- The explicit Euclidean-to-canonical coordinate transition is injective. -/
theorem injective_euclideanCoordinateToCanonical
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d) :
    Function.Injective (fun w : NSRSAmbient d =>
      WithLp.ofLp
        ((euclideanRankSelectedProductDerivativeEquiv data.forward
          (hclean.1.of_le (by norm_num)) x) w)) := by
  intro u v huv
  apply (euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x).injective
  have h := congrArg (WithLp.toLp 2) huv
  simpa using h

/-- The Euclidean inverse-COV source cell is exactly the preimage of the
canonical product subcell under the explicit coordinate transition.  Thus the
`hcell` premise of the nonlinear product-disintegration interface can be
instantiated for this pair of sets. -/
theorem euclideanCoordinateCell_eq_preimage_canonicalOwnedCoordinateSubcell
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d) (cell : Set (NSRSAmbient d)) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let chart := euclideanRankSelectedProductChart data.forward hf x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
    let T := fun w : NSRSAmbient d => WithLp.ofLp (e w)
    e ⁻¹' (chart '' cell) =
      T ⁻¹' (canonicalOwnedCoordinateSubcell data hclean x cell) := by
  dsimp only
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let chart := euclideanRankSelectedProductChart data.forward hf x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
  let T := fun w : NSRSAmbient d => WithLp.ofLp (e w)
  have himage : T '' (e ⁻¹' (chart '' cell)) =
      canonicalOwnedCoordinateSubcell data hclean x cell := by
    simpa only [T, e, chart, hf] using
      (withLpOfLp_euclideanInverse_preimage_image_eq_canonicalOwnedCoordinateSubcell
        data hclean x cell)
  rw [← himage, Set.preimage_image_eq]
  exact injective_euclideanCoordinateToCanonical data hclean x

end
end VPSP.G2_2CoordinateCellExactPreimage20260923

#print axioms VPSP.G2_2CoordinateCellExactPreimage20260923.injective_euclideanCoordinateToCanonical
#print axioms VPSP.G2_2CoordinateCellExactPreimage20260923.euclideanCoordinateCell_eq_preimage_canonicalOwnedCoordinateSubcell
