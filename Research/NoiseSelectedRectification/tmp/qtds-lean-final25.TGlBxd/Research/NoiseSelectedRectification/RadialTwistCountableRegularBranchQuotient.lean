import Mathlib.Analysis.Normed.Group.Tannery
import Research.NoiseSelectedRectification.PlanarMehlerKernel
import Research.NoiseSelectedRectification.RadialTwistPositiveNoiseVelocity

/-!
# Countable regular-branch quotient gate

An unbounded radial phase can produce infinitely many regular preimages.  This
file replaces an unjustified finite-fiber promotion by the exact Tannery gate:
branchwise limits may be summed only under one summable, eventually uniform
majorant.  It is an assembly theorem, not a proof that the actual radial fiber
has been enumerated or that its Gaussian branch weights satisfy the majorant.
-/

namespace VPSP.RadialTwistCountableRegularBranchQuotient

open Filter Topology
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.GaussianRadialTwistProbability
open VPSP.PlanarMehlerKernel
open VPSP.RadialTwistCoreJacobian
open VPSP.PosteriorMultibranchQuotient

noncomputable section

/-- A duplicate-free enumeration of the complete regular zero-noise fiber.
Unlike the finite interface, summability is supplied separately and cannot be
deduced from this geometric structure. -/
structure CountableRegularPreimageEnumeration
    (ι : Type*) [Countable ι] (κ t : ℝ) (z : ℝ × ℝ) where
  point : ι → ℝ × ℝ
  hits : ∀ i, straightInterpolation κ t (point i) = z
  complete : ∀ x, straightInterpolation κ t x = z → ∃ i, point i = x
  injective : Function.Injective point
  noncritical : ∀ i, (straightInterpolationDerivative κ t (point i)).det ≠ 0

def countableRegularBranchWeight
    {ι : Type*} [Countable ι] {κ t : ℝ} {z : ℝ × ℝ}
    (branches : CountableRegularPreimageEnumeration ι κ t z) (i : ι) : ℝ :=
  (standardGaussianDensity (branches.point i)).toReal /
    |(straightInterpolationDerivative κ t (branches.point i)).det|

def countableRegularBranchDrift
    {ι : Type*} [Countable ι] {κ t : ℝ} {z : ℝ × ℝ}
    (branches : CountableRegularPreimageEnumeration ι κ t z) (i : ι) : ℝ × ℝ :=
  affineRadialTwist κ (branches.point i) - branches.point i

def totalCountableRegularBranchWeight
    {ι : Type*} [Countable ι] {κ t : ℝ} {z : ℝ × ℝ}
    (branches : CountableRegularPreimageEnumeration ι κ t z) : ℝ :=
  ∑' i, countableRegularBranchWeight branches i

def totalCountableRegularBranchNumerator
    {ι : Type*} [Countable ι] {κ t : ℝ} {z : ℝ × ℝ}
    (branches : CountableRegularPreimageEnumeration ι κ t z) : ℝ × ℝ :=
  ∑' i, countableRegularBranchWeight branches i •
    countableRegularBranchDrift branches i

theorem countableRegularBranchWeight_pos
    {ι : Type*} [Countable ι] {κ t : ℝ} {z : ℝ × ℝ}
    (branches : CountableRegularPreimageEnumeration ι κ t z) (i : ι) :
    0 < countableRegularBranchWeight branches i := by
  unfold countableRegularBranchWeight
  apply div_pos
  · exact ENNReal.toReal_pos
      (standardGaussianDensity_pos (branches.point i)).ne'
      (standardGaussianDensity_ne_top (branches.point i))
  · exact abs_pos.mpr (branches.noncritical i)

theorem totalCountableRegularBranchWeight_pos
    {ι : Type*} [Countable ι] [Nonempty ι] {κ t : ℝ} {z : ℝ × ℝ}
    (branches : CountableRegularPreimageEnumeration ι κ t z)
    (hsum : Summable (countableRegularBranchWeight branches)) :
    0 < totalCountableRegularBranchWeight branches := by
  let i : ι := Classical.choice inferInstance
  exact hsum.tsum_pos
    (fun j => (countableRegularBranchWeight_pos branches j).le)
    i (countableRegularBranchWeight_pos branches i)

/-- Tannery assembly for the complete countable denominator. -/
theorem countableBranchDenominator_tendsto
    {ι A : Type*} [Countable ι] {l : Filter A}
    {κ t : ℝ} {z : ℝ × ℝ}
    (branches : CountableRegularPreimageEnumeration ι κ t z)
    (branchDenominator : A → ι → ℝ) (bound : ι → ℝ)
    (hbound : Summable bound)
    (hbranch : ∀ i, Tendsto (fun a => branchDenominator a i) l
      (𝓝 (countableRegularBranchWeight branches i)))
    (hdom : ∀ᶠ a in l, ∀ i, ‖branchDenominator a i‖ ≤ bound i) :
    Tendsto (fun a => ∑' i, branchDenominator a i) l
      (𝓝 (totalCountableRegularBranchWeight branches)) := by
  simpa [totalCountableRegularBranchWeight] using
    tendsto_tsum_of_dominated_convergence hbound hbranch hdom

/-- Tannery assembly for the complete countable vector numerator. -/
theorem countableBranchNumerator_tendsto
    {ι A : Type*} [Countable ι] {l : Filter A}
    {κ t : ℝ} {z : ℝ × ℝ}
    (branches : CountableRegularPreimageEnumeration ι κ t z)
    (branchNumerator : A → ι → ℝ × ℝ) (bound : ι → ℝ)
    (hbound : Summable bound)
    (hbranch : ∀ i, Tendsto (fun a => branchNumerator a i) l
      (𝓝 (countableRegularBranchWeight branches i •
        countableRegularBranchDrift branches i)))
    (hdom : ∀ᶠ a in l, ∀ i, ‖branchNumerator a i‖ ≤ bound i) :
    Tendsto (fun a => ∑' i, branchNumerator a i) l
      (𝓝 (totalCountableRegularBranchNumerator branches)) := by
  simpa [totalCountableRegularBranchNumerator] using
    tendsto_tsum_of_dominated_convergence hbound hbranch hdom

/-- The actual countable quotient limit after both scalar and vector Tannery
gates have been discharged. -/
theorem countableRegularBranchVelocity_tendsto
    {ι A : Type*} [Countable ι] [Nonempty ι] {l : Filter A}
    {κ t : ℝ} {z : ℝ × ℝ}
    (branches : CountableRegularPreimageEnumeration ι κ t z)
    (branchDenominator : A → ι → ℝ) (denominatorBound : ι → ℝ)
    (branchNumerator : A → ι → ℝ × ℝ) (numeratorBound : ι → ℝ)
    (hweight : Summable (countableRegularBranchWeight branches))
    (hdenBound : Summable denominatorBound)
    (hnumBound : Summable numeratorBound)
    (hdenBranch : ∀ i, Tendsto (fun a => branchDenominator a i) l
      (𝓝 (countableRegularBranchWeight branches i)))
    (hnumBranch : ∀ i, Tendsto (fun a => branchNumerator a i) l
      (𝓝 (countableRegularBranchWeight branches i •
        countableRegularBranchDrift branches i)))
    (hdenDom : ∀ᶠ a in l, ∀ i, ‖branchDenominator a i‖ ≤ denominatorBound i)
    (hnumDom : ∀ᶠ a in l, ∀ i, ‖branchNumerator a i‖ ≤ numeratorBound i) :
    Tendsto
      (fun a => branchVelocity (∑' i, branchNumerator a i)
        (∑' i, branchDenominator a i)) l
      (𝓝 (branchVelocity (totalCountableRegularBranchNumerator branches)
        (totalCountableRegularBranchWeight branches))) := by
  have hD := countableBranchDenominator_tendsto branches branchDenominator
    denominatorBound hdenBound hdenBranch hdenDom
  have hN := countableBranchNumerator_tendsto branches branchNumerator
    numeratorBound hnumBound hnumBranch hnumDom
  have hDpos := totalCountableRegularBranchWeight_pos branches hweight
  simpa [branchVelocity] using (hD.inv₀ (ne_of_gt hDpos)).smul hN

end

end VPSP.RadialTwistCountableRegularBranchQuotient

#print axioms VPSP.RadialTwistCountableRegularBranchQuotient.totalCountableRegularBranchWeight_pos
#print axioms VPSP.RadialTwistCountableRegularBranchQuotient.countableRegularBranchVelocity_tendsto
