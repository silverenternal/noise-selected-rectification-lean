import Research.NoiseSelectedRectification.R7FiniteTargetTaggedSquareBranches20260923
import Research.NoiseSelectedRectification.R7FiniteProductZeroFibreNullity20260923

/-!
# R7 finite three-piece tagged-square reassembly

For a fixed closed positive square window, this atom reassembles the two
nonzero tagged branches together with the isolated `x = 0` fibre.  The latter
has exactly zero mass under the target joint Lebesgue density, so its image can
be removed after—not before—the three-way restriction identity.  This is a
finite-window statement only; it contains no exhaustion, normalization,
posterior, or total-variation claim.
-/
namespace VPSP.R7FiniteThreePieceTaggedSquareReassembly20260923

open MeasureTheory Set
open VPSP.R7TargetBindDensityBridge20260923
open VPSP.R7FiniteTargetTaggedSquareBranches20260923
open VPSP.R7FiniteJointWeightedTaggedSquareTransport20260923
open VPSP.R7FiniteProductZeroFibreNullity20260923
noncomputable section

/-- The isolated third branch in the target-bind coordinates. -/
def r7ZeroSquareBranchSet : Set (ℝ × ℝ) := zeroXFibre

/-- The explicit positive/negative/zero three-piece window.  The zero piece is
kept even though a strictly positive square annulus does not meet it, because
its nullity is the fact needed to justify its subsequent removal. -/
def r7ThreePieceSquareWindow (a b : ℝ) : Set (ℝ × ℝ) :=
  (r7PositiveSquareBranchSet a b ∪ r7NegativeSquareBranchSet a b) ∪
    r7ZeroSquareBranchSet

lemma measurableSet_r7ZeroSquareBranchSet : MeasurableSet r7ZeroSquareBranchSet :=
  measurableSet_zeroXFibre

lemma measurableSet_r7ThreePieceSquareWindow (a b : ℝ) :
    MeasurableSet (r7ThreePieceSquareWindow a b) :=
  ((measurableSet_r7PositiveSquareBranchSet a b).union
    (measurableSet_r7NegativeSquareBranchSet a b)).union
      measurableSet_r7ZeroSquareBranchSet

lemma disjoint_r7PositiveSquareBranchSet_r7NegativeSquareBranchSet (a b : ℝ) :
    Disjoint (r7PositiveSquareBranchSet a b) (r7NegativeSquareBranchSet a b) := by
  refine Set.disjoint_left.2 fun z hzpos hzneg => ?_
  have hp : 0 < z.1 := hzpos.1.1
  have hn : z.1 < 0 := hzneg.1.1
  exact (not_lt_of_ge (le_of_lt hp)) hn

lemma disjoint_r7NonzeroSquareBranchSet_r7ZeroSquareBranchSet (a b : ℝ) :
    Disjoint (r7PositiveSquareBranchSet a b ∪ r7NegativeSquareBranchSet a b)
      r7ZeroSquareBranchSet := by
  refine Set.disjoint_left.2 fun z hzn hz0 => ?_
  rcases hzn with hp | hn
  · exact (ne_of_gt hp.1.1) hz0
  · exact (ne_of_lt hn.1.1) hz0

/-- The third branch is null for the literal target joint density. -/
theorem r7TargetJointDensity_zeroSquareBranch_eq_zero (L beta : ℝ) (J : Set ℝ) :
    ((volume.prod volume).withDensity (r7TargetJointDensity L beta J)).restrict
      r7ZeroSquareBranchSet = 0 := by
  exact restrict_withDensity_volume_prod_zeroXFibre_eq_zero volume
    (r7TargetJointDensity L beta J)

/-- Before transport, the finite positive, negative, and zero branches are an
exact disjoint restriction reassembly of their declared three-piece window. -/
theorem r7TargetJointDensity_restrict_threePiece_eq
    (L beta : ℝ) (J : Set ℝ) (a b : ℝ) :
    ((volume.prod volume).withDensity (r7TargetJointDensity L beta J)).restrict
        (r7ThreePieceSquareWindow a b) =
      r7TargetPositiveSquareBranch L beta J a b +
        r7TargetNegativeSquareBranch L beta J a b +
          ((volume.prod volume).withDensity (r7TargetJointDensity L beta J)).restrict
            r7ZeroSquareBranchSet := by
  let μ : Measure (ℝ × ℝ) :=
    (volume.prod volume).withDensity (r7TargetJointDensity L beta J)
  have hpn :
      μ.restrict (r7PositiveSquareBranchSet a b ∪ r7NegativeSquareBranchSet a b) =
        μ.restrict (r7PositiveSquareBranchSet a b) +
          μ.restrict (r7NegativeSquareBranchSet a b) :=
    Measure.restrict_union
      (disjoint_r7PositiveSquareBranchSet_r7NegativeSquareBranchSet a b)
      (measurableSet_r7NegativeSquareBranchSet a b)
  have hthree :
      μ.restrict (r7ThreePieceSquareWindow a b) =
        μ.restrict (r7PositiveSquareBranchSet a b ∪ r7NegativeSquareBranchSet a b) +
          μ.restrict r7ZeroSquareBranchSet := by
    exact Measure.restrict_union
      (disjoint_r7NonzeroSquareBranchSet_r7ZeroSquareBranchSet a b)
      measurableSet_r7ZeroSquareBranchSet
  change μ.restrict (r7ThreePieceSquareWindow a b) = _
  rw [hthree, hpn,
    ← r7TargetPositiveSquareBranch_eq_restrict_targetDensity L beta J a b,
    ← r7TargetNegativeSquareBranch_eq_restrict_targetDensity L beta J a b]

/-- After the measurable tagged-square coordinate, the isolated third branch
vanishes and the two certified finite branch transports are the whole image of
the declared three-piece window. -/
theorem map_r7TargetJointDensity_restrict_threePiece_eq_twoTaggedBranches
    (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    Measure.map squareSignJointMap
      (((volume.prod volume).withDensity (r7TargetJointDensity L beta J)).restrict
        (r7ThreePieceSquareWindow a b)) =
      Measure.map tagPosJointMap (r7TargetSquareCoordinateBranch L beta J a b) +
        Measure.map tagNegJointMap (r7TargetSquareCoordinateBranch L beta J a b) := by
  rw [r7TargetJointDensity_restrict_threePiece_eq L beta J a b,
    Measure.map_add _ _ measurable_squareSignJointMap,
    Measure.map_add _ _ measurable_squareSignJointMap,
    map_r7TargetPositiveSquareBranch_Icc L beta J hJ a b ha hab,
    map_r7TargetNegativeSquareBranch_Icc L beta J hJ a b ha hab,
    r7TargetJointDensity_zeroSquareBranch_eq_zero L beta J,
    Measure.map_zero, add_zero]

end
end VPSP.R7FiniteThreePieceTaggedSquareReassembly20260923

#print axioms VPSP.R7FiniteThreePieceTaggedSquareReassembly20260923.r7TargetJointDensity_restrict_threePiece_eq
#print axioms VPSP.R7FiniteThreePieceTaggedSquareReassembly20260923.map_r7TargetJointDensity_restrict_threePiece_eq_twoTaggedBranches
