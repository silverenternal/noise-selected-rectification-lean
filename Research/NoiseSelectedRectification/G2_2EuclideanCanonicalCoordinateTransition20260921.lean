import Research.NoiseSelectedRectification.P2NSRSCanonicalNormalTangentSections
import Research.NoiseSelectedRectification.P2NSRSEuclideanProductCoordinate

/-!
# Euclidean inverse preimage versus canonical product coordinates

The two coordinate domains have different types.  The Euclidean inverse COV
uses an ambient pullback through the derivative equivalence, whereas the
normal-tube bridge uses the raw range×kernel coordinate image.  This file
proves their exact set relation through the explicit transition
`WithLp.ofLp ∘ e`; it does not incorrectly identify their volume measures.
-/

namespace VPSP.G2_2EuclideanCanonicalCoordinateTransition20260921

open Set
open VPSP.P1CleanStratumLocalGeometry VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1RankSelectedProductCoV VPSP.P1RankSelectedInverseTubeDifferential
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSLocalCOVCell VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSEuclideanProductCoordinate

noncomputable section

/-- The image of the Euclidean inverse-COV ambient preimage under the explicit
linear/product transition is exactly the canonical normal×tangent coordinate
subcell.  This resolves the set-level mismatch in the product bridge.  A
measure transport still needs the Jacobian of `e` and the `WithLp` product
measure transport; it is deliberately not hidden in this equality. -/
theorem withLpOfLp_euclideanInverse_preimage_image_eq_canonicalOwnedCoordinateSubcell
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d) (cell : Set (NSRSAmbient d)) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let chart := euclideanRankSelectedProductChart data.forward hf x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
    (fun w => WithLp.ofLp (e w)) '' (e ⁻¹' (chart '' cell)) =
      canonicalOwnedCoordinateSubcell data hclean x cell := by
  dsimp only
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let rawChart := rankSelectedOrthogonalProductChart data.forward hf x
  let chart := euclideanRankSelectedProductChart data.forward hf x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
  ext p
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases hw with ⟨z, hz, heq⟩
    have hraw : (e w).ofLp = rawChart z := by
      rw [← heq]
      rfl
    change ∃ z ∈ cell,
      localCOVCellChart data hclean x (canonicalTargetToAmbient data hclean x) z =
        canonicalTargetToAmbient data hclean x ((e w).ofLp)
    refine ⟨z, hz, ?_⟩
    apply (canonicalTargetToAmbient data hclean x).symm.injective
    change (canonicalTargetToAmbient data hclean x).symm
        (ambientizedRankSelectedProductChart data.forward hf x
          (canonicalTargetToAmbient data hclean x) z) = _
    rw [target_coordinate_of_ambientizedRankSelectedProductChart]
    simpa using hraw.symm
  · intro hp
    rcases hp with ⟨z, hz, hcoord⟩
    let w := e.symm (WithLp.toLp 2 (rawChart z))
    refine ⟨w, ?_, ?_⟩
    · change e w ∈ chart '' cell
      refine ⟨z, hz, ?_⟩
      dsimp [w]
      rw [e.apply_symm_apply]
      rfl
    · change WithLp.ofLp (e w) = p
      rw [show e w = WithLp.toLp 2 (rawChart z) by
        dsimp [w]
        rw [e.apply_symm_apply], WithLp.ofLp_toLp]
      have hrawp := congrArg (canonicalTargetToAmbient data hclean x).symm hcoord
      change (canonicalTargetToAmbient data hclean x).symm
          (ambientizedRankSelectedProductChart data.forward hf x
            (canonicalTargetToAmbient data hclean x) z) = _ at hrawp
      rw [target_coordinate_of_ambientizedRankSelectedProductChart] at hrawp
      simpa using hrawp

end
end VPSP.G2_2EuclideanCanonicalCoordinateTransition20260921

#print axioms VPSP.G2_2EuclideanCanonicalCoordinateTransition20260921.withLpOfLp_euclideanInverse_preimage_image_eq_canonicalOwnedCoordinateSubcell
