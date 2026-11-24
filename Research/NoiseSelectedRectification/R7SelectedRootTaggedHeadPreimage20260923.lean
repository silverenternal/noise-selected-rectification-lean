import Research.NoiseSelectedRectification.R7TaggedTargetCommonReference20260923
import Research.NoiseSelectedRectification.R7SelectedRootPhysicalHeadCandidate20260923

/-!
# R7 selected-head tagged-coordinate preimage

The literal physical selected head is exactly the inverse image of the strict
positive tagged square head under normal skew followed by the tagged
square/sign coordinate.  In particular the `x = 0` fibre is excluded by the
strict lower bound, without assigning it to either sign branch.
-/
namespace VPSP.R7SelectedRootTaggedHeadPreimage20260923

open MeasureTheory Set
open VPSP.R7SelectedRootPhysicalHeadCandidate20260923
open VPSP.R7PhysicalRawSquareBranchInterchange20260923
open VPSP.R7FiniteJointWeightedTaggedSquareTransport20260923
open VPSP.R7FiniteTaggedSquareMap20260923
open VPSP.R7FinitePositiveBranchMap20260923
noncomputable section

/-- The selected head in tagged manuscript coordinates.  The sign tag is
retained in the ambient state but the selection itself is by strict positive
square coordinate. -/
def r7TaggedSelectedRootHead (T : ℕ → ℝ) (n : ℕ) : Set ((ℝ × ℝ) × ℝ) :=
  {a | 0 < a.1.1 ∧ a.1.1 ≤ T n}

lemma measurableSet_r7TaggedSelectedRootHead (T : ℕ → ℝ) (n : ℕ) :
    MeasurableSet (r7TaggedSelectedRootHead T n) := by
  unfold r7TaggedSelectedRootHead
  exact (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)).inter
    (measurableSet_le (measurable_fst.comp measurable_fst) measurable_const)

/-- Normal skew leaves the physical `x` coordinate unchanged, so the strict
selected physical head is the exact tagged-head preimage. -/
theorem preimage_r7TaggedSelectedRootHead_squareSignJoint_r7NormalSkew
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    (squareSignJointMap ∘ r7NormalSkewMap L beta) ⁻¹'
      r7TaggedSelectedRootHead T n =
      r7SelectedRootPhysicalHead T n := by
  ext z
  rcases z with ⟨x, y⟩
  simp [Function.comp_def, r7TaggedSelectedRootHead,
    r7SelectedRootPhysicalHead, r7NormalSkewMap, squareSignJointMap, squareSignMap, squareMap]

end
end VPSP.R7SelectedRootTaggedHeadPreimage20260923

#print axioms VPSP.R7SelectedRootTaggedHeadPreimage20260923.measurableSet_r7TaggedSelectedRootHead
#print axioms VPSP.R7SelectedRootTaggedHeadPreimage20260923.preimage_r7TaggedSelectedRootHead_squareSignJoint_r7NormalSkew
