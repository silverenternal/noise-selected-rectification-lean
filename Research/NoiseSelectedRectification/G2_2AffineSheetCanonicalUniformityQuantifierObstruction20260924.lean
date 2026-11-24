import Research.NoiseSelectedRectification.G2_2AffineSheetCanonicalNonescapeBridge20260923

/-!
# Quantifier obstruction for affine canonical nonescape

The registered affine geometry gives a reciprocal-grid COV witness separately
at every literal sheet point.  This module formalizes the minimal logical
reason that this fact cannot by itself provide the uniform grid witness used
by the canonical-nonescape bridge: pointwise natural-number witnesses need
not be bounded on a noncompact index set.

It is a quantifier countermodel only.  It neither asserts that the actual
strict-IFT selector is unbounded nor refutes the affine-sheet mathematical
claim.  A proof of source-selection translation naturality, or a direct
uniform selected-chart certificate, is still capable of closing the genuine
geometric gap.
-/

namespace VPSP.G2_2AffineSheetCanonicalUniformityQuantifierObstruction20260924

open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.P2NSRSCleanStratumCompatibility VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCanonicalGridCOV

/-- A minimal predicate with the same `∀ point, ∃ grid index` quantifier
shape as the pointwise reciprocal-grid COV theorem. -/
def PointwiseGridWitness (point grid : ℕ) : Prop := point < grid

/-- Every point has a grid witness. -/
theorem pointwiseGridWitness_exists (point : ℕ) :
    ∃ grid : ℕ, PointwiseGridWitness point grid :=
  ⟨point + 1, Nat.lt_succ_self point⟩

/-- Those witnesses cannot be replaced by one grid index for all points. -/
theorem not_exists_uniform_pointwiseGridWitness :
    ¬ ∃ grid : ℕ, ∀ point : ℕ, PointwiseGridWitness point grid := by
  rintro ⟨grid, hgrid⟩
  exact (Nat.lt_irrefl grid) (hgrid grid)

/-- Thus the bare quantifier transformation needed for affine canonical
nonescape is invalid without an additional uniformity premise. -/
theorem pointwise_exists_does_not_imply_uniform_exists :
    (∀ point : ℕ, ∃ grid : ℕ, PointwiseGridWitness point grid) ∧
      ¬ ∃ grid : ℕ, ∀ point : ℕ, PointwiseGridWitness point grid :=
  ⟨pointwiseGridWitness_exists, not_exists_uniform_pointwiseGridWitness⟩

/-- The actual affine API has exactly the pointwise reciprocal-grid witness
shape.  This theorem records its verified input without turning its quantifier
into a uniform one. -/
theorem affineSheet_pointwise_reciprocalGridCertificate :
    ∀ q : affineSheetPlaneStratum (),
      ∃ grid : ℕ,
        IsReciprocalGridCanonicalOwnedCOVCell affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility () q grid := by
  intro q
  exact exists_reciprocalGridCanonicalOwnedCOVCell affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership () q

end VPSP.G2_2AffineSheetCanonicalUniformityQuantifierObstruction20260924

#print axioms VPSP.G2_2AffineSheetCanonicalUniformityQuantifierObstruction20260924.pointwiseGridWitness_exists
#print axioms VPSP.G2_2AffineSheetCanonicalUniformityQuantifierObstruction20260924.not_exists_uniform_pointwiseGridWitness
#print axioms VPSP.G2_2AffineSheetCanonicalUniformityQuantifierObstruction20260924.pointwise_exists_does_not_imply_uniform_exists
#print axioms VPSP.G2_2AffineSheetCanonicalUniformityQuantifierObstruction20260924.affineSheet_pointwise_reciprocalGridCertificate
