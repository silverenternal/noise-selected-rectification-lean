import Research.NoiseSelectedRectification.RadialTwistPositiveNoiseVelocity

/-!
# Finite regular-branch quotient limit for the radial twist

This file is a finite **local/truncation algebra** parent after branchwise
scalar and vector approximate-identity limits have been proved.  Its points
are distinct and every actual straight-interpolation Jacobian is
nondegenerate.  It does not assert that a true radial-twist fiber is finite or
that the selected branches exhaust it.  Promoting the result to the actual
posterior requires a separate infinite-branch/tail theorem.

The analytic R0-A1/A2 obligations remain separate: parameter-dependent local
change of variables, branchwise Gaussian approximation, quantitative control
of every omitted branch, and exchange of the infinite branch sum with the
refresh limit are not asserted here.
-/

namespace VPSP.RadialTwistFiniteRegularBranchQuotient

open Filter Set Topology
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.GaussianRadialTwistProbability
open VPSP.PlanarMehlerKernel
open VPSP.RadialTwistCoreJacobian
open VPSP.RadialTwistOUContractedMap
open VPSP.PosteriorMultibranchQuotient

noncomputable section

/-- A finite, duplicate-free selection of regular preimages of `z` under the
actual zero-noise straight interpolation.  This is deliberately only a local
or truncated branch family; it carries no exhaustiveness field. -/
structure RegularPreimageEnumeration
    (ι : Type*) [Fintype ι] (κ t : ℝ) (z : ℝ × ℝ) where
  point : ι → ℝ × ℝ
  hits : ∀ i, straightInterpolation κ t (point i) = z
  injective : Function.Injective point
  noncritical : ∀ i, (straightInterpolationDerivative κ t (point i)).det ≠ 0

/-- The classical regular-value mass attached to one actual radial-twist
branch: source density divided by the absolute Jacobian determinant. -/
def regularBranchWeight
    {ι : Type*} [Fintype ι] {κ t : ℝ} {z : ℝ × ℝ}
    (branches : RegularPreimageEnumeration ι κ t z) (i : ι) : ℝ :=
  (standardGaussianDensity (branches.point i)).toReal /
    |(straightInterpolationDerivative κ t (branches.point i)).det|

/-- The exact zero-noise drift selected on one enumerated preimage branch. -/
def regularBranchDrift
    {ι : Type*} [Fintype ι] {κ t : ℝ} {z : ℝ × ℝ}
    (branches : RegularPreimageEnumeration ι κ t z) (i : ι) : ℝ × ℝ :=
  affineRadialTwist κ (branches.point i) - branches.point i

/-- The response appearing literally in the positive-noise posterior
numerator before taking the refresh limit. -/
def regularBranchConditionalResponse
    {ι : Type*} [Fintype ι] {κ t : ℝ} {z : ℝ × ℝ}
    (branches : RegularPreimageEnumeration ι κ t z) (i : ι) : ℝ × ℝ :=
  (1 - t)⁻¹ • (affineRadialTwist κ (branches.point i) - z)

/-- At a true zero-noise preimage and away from `t = 1`, the literal
posterior response equals the branch drift. -/
theorem regularBranchConditionalResponse_eq_drift
    {ι : Type*} [Fintype ι] {κ t : ℝ} {z : ℝ × ℝ}
    (branches : RegularPreimageEnumeration ι κ t z)
    (ht : t < 1) (i : ι) :
    regularBranchConditionalResponse branches i =
      regularBranchDrift branches i := by
  unfold regularBranchConditionalResponse regularBranchDrift
  exact (conditional_displacement_eq_inv_smul
    (ne_of_lt ht)
    (branches.hits i).symm).symm

/-- Truncated regular-value denominator, retaining every selected Jacobian
weight. -/
def totalRegularBranchWeight
    {ι : Type*} [Fintype ι] {κ t : ℝ} {z : ℝ × ℝ}
    (branches : RegularPreimageEnumeration ι κ t z) : ℝ :=
  ∑ i, regularBranchWeight branches i

/-- Truncated regular-value numerator, retaining every selected branch drift. -/
def totalRegularBranchNumerator
    {ι : Type*} [Fintype ι] {κ t : ℝ} {z : ℝ × ℝ}
    (branches : RegularPreimageEnumeration ι κ t z) : ℝ × ℝ :=
  ∑ i, regularBranchWeight branches i • regularBranchDrift branches i

/-- Normalized posterior weight of one branch in the regular-value limit. -/
def regularBranchPosteriorWeight
    {ι : Type*} [Fintype ι] {κ t : ℝ} {z : ℝ × ℝ}
    (branches : RegularPreimageEnumeration ι κ t z) (i : ι) : ℝ :=
  regularBranchWeight branches i / totalRegularBranchWeight branches

/-- A finite sum of branchwise positive-noise denominator contributions. -/
def finiteBranchDenominator
    {ι A : Type*} [Fintype ι]
    (branchDenominator : ι → A → ℝ) (a : A) : ℝ :=
  ∑ i, branchDenominator i a

/-- A finite sum of branchwise positive-noise numerator contributions. -/
def finiteBranchNumerator
    {ι A : Type*} [Fintype ι]
    (branchNumerator : ι → A → ℝ × ℝ) (a : A) : ℝ × ℝ :=
  ∑ i, branchNumerator i a

theorem regularBranchWeight_pos
    {ι : Type*} [Fintype ι] {κ t : ℝ} {z : ℝ × ℝ}
    (branches : RegularPreimageEnumeration ι κ t z) (i : ι) :
    0 < regularBranchWeight branches i := by
  unfold regularBranchWeight
  apply div_pos
  · exact ENNReal.toReal_pos
      (standardGaussianDensity_pos (branches.point i)).ne'
      (standardGaussianDensity_ne_top (branches.point i))
  · exact abs_pos.mpr (branches.noncritical i)

/-- A nonempty finite selection of regular branches has strictly positive
total limiting mass. -/
theorem totalRegularBranchWeight_pos
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {κ t : ℝ} {z : ℝ × ℝ}
    (branches : RegularPreimageEnumeration ι κ t z) :
    0 < totalRegularBranchWeight branches := by
  unfold totalRegularBranchWeight
  apply Finset.sum_pos
  · intro i _
    exact regularBranchWeight_pos branches i
  · exact Finset.univ_nonempty

theorem regularBranchPosteriorWeights_sum_one
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {κ t : ℝ} {z : ℝ × ℝ}
    (branches : RegularPreimageEnumeration ι κ t z) :
    ∑ i, regularBranchPosteriorWeight branches i = 1 := by
  have htotal := ne_of_gt (totalRegularBranchWeight_pos branches)
  unfold regularBranchPosteriorWeight totalRegularBranchWeight
  rw [← Finset.sum_div]
  exact div_self htotal

/-- The limiting truncated quotient is explicitly the convex finite-branch
average; the sum includes every selected branch and its Jacobian weight. -/
theorem regularBranchVelocity_eq_weighted_average
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {κ t : ℝ} {z : ℝ × ℝ}
    (branches : RegularPreimageEnumeration ι κ t z) :
    branchVelocity
        (totalRegularBranchNumerator branches)
        (totalRegularBranchWeight branches) =
      ∑ i, regularBranchPosteriorWeight branches i •
        regularBranchDrift branches i := by
  unfold branchVelocity totalRegularBranchNumerator
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul]
  unfold regularBranchPosteriorWeight
  congr 1
  rw [div_eq_mul_inv, mul_comm]

/-- Branchwise scalar approximate-identity limits sum to the selected finite
Jacobian-weighted denominator. -/
theorem finiteBranchDenominator_tendsto
    {ι A : Type*} [Fintype ι] {l : Filter A}
    {κ t : ℝ} {z : ℝ × ℝ}
    (branches : RegularPreimageEnumeration ι κ t z)
    (branchDenominator : ι → A → ℝ)
    (hbranch : ∀ i, Tendsto (branchDenominator i) l
      (𝓝 (regularBranchWeight branches i))) :
    Tendsto (finiteBranchDenominator branchDenominator) l
      (𝓝 (totalRegularBranchWeight branches)) := by
  unfold finiteBranchDenominator totalRegularBranchWeight
  exact tendsto_finsetSum Finset.univ fun i _ => hbranch i

/-- Branchwise vector approximate-identity limits sum to the selected finite
Jacobian-weighted numerator. -/
theorem finiteBranchNumerator_tendsto
    {ι A : Type*} [Fintype ι] {l : Filter A}
    {κ t : ℝ} {z : ℝ × ℝ}
    (branches : RegularPreimageEnumeration ι κ t z)
    (branchNumerator : ι → A → ℝ × ℝ)
    (hbranch : ∀ i, Tendsto (branchNumerator i) l
      (𝓝 (regularBranchWeight branches i • regularBranchDrift branches i))) :
    Tendsto (finiteBranchNumerator branchNumerator) l
      (𝓝 (totalRegularBranchNumerator branches)) := by
  unfold finiteBranchNumerator totalRegularBranchNumerator
  exact tendsto_finsetSum Finset.univ fun i _ => hbranch i

/-- Once every branch in a finite regular truncation has its scalar and vector
local limit, that truncated quotient converges to its Jacobian-weighted branch
average.  This theorem alone says nothing about omitted radial branches. -/
theorem finiteRegularBranchVelocity_tendsto
    {ι A : Type*} [Fintype ι] [Nonempty ι] {l : Filter A}
    {κ t : ℝ} {z : ℝ × ℝ}
    (branches : RegularPreimageEnumeration ι κ t z)
    (branchDenominator : ι → A → ℝ)
    (branchNumerator : ι → A → ℝ × ℝ)
    (hdenominator : ∀ i, Tendsto (branchDenominator i) l
      (𝓝 (regularBranchWeight branches i)))
    (hnumerator : ∀ i, Tendsto (branchNumerator i) l
      (𝓝 (regularBranchWeight branches i • regularBranchDrift branches i))) :
    Tendsto
      (fun a => branchVelocity
        (finiteBranchNumerator branchNumerator a)
        (finiteBranchDenominator branchDenominator a))
      l
      (𝓝 (branchVelocity
        (totalRegularBranchNumerator branches)
        (totalRegularBranchWeight branches))) := by
  have hD := finiteBranchDenominator_tendsto branches branchDenominator hdenominator
  have hN := finiteBranchNumerator_tendsto branches branchNumerator hnumerator
  have hDpos := totalRegularBranchWeight_pos branches
  have hInv := hD.inv₀ (ne_of_gt hDpos)
  simpa [branchVelocity] using hInv.smul hN

/-- Project-facing form of the quotient theorem.  Its vector hypotheses use
the response appearing literally in the actual posterior numerator; the
preimage identity converts every branch to its zero-noise drift without
dropping any branch inside the declared finite truncation. -/
theorem finiteRegularBranchVelocity_tendsto_of_conditionalResponse
    {ι A : Type*} [Fintype ι] [Nonempty ι] {l : Filter A}
    {κ t : ℝ} {z : ℝ × ℝ}
    (branches : RegularPreimageEnumeration ι κ t z)
    (ht : t < 1)
    (branchDenominator : ι → A → ℝ)
    (branchNumerator : ι → A → ℝ × ℝ)
    (hdenominator : ∀ i, Tendsto (branchDenominator i) l
      (𝓝 (regularBranchWeight branches i)))
    (hnumerator : ∀ i, Tendsto (branchNumerator i) l
      (𝓝 (regularBranchWeight branches i •
        regularBranchConditionalResponse branches i))) :
    Tendsto
      (fun a => branchVelocity
        (finiteBranchNumerator branchNumerator a)
        (finiteBranchDenominator branchDenominator a))
      l
      (𝓝 (branchVelocity
        (totalRegularBranchNumerator branches)
        (totalRegularBranchWeight branches))) := by
  apply finiteRegularBranchVelocity_tendsto branches
    branchDenominator branchNumerator hdenominator
  intro i
  simpa [regularBranchConditionalResponse_eq_drift branches ht i] using
    hnumerator i

/-- Positivity of the limiting regular mass also forces the summed
finite-noise denominator to be eventually positive. -/
theorem eventually_finiteBranchDenominator_pos
    {ι A : Type*} [Fintype ι] [Nonempty ι] {l : Filter A}
    {κ t : ℝ} {z : ℝ × ℝ}
    (branches : RegularPreimageEnumeration ι κ t z)
    (branchDenominator : ι → A → ℝ)
    (hdenominator : ∀ i, Tendsto (branchDenominator i) l
      (𝓝 (regularBranchWeight branches i))) :
    ∀ᶠ a in l, 0 < finiteBranchDenominator branchDenominator a := by
  have hD := finiteBranchDenominator_tendsto branches branchDenominator hdenominator
  exact hD.eventually (Ioi_mem_nhds (totalRegularBranchWeight_pos branches))

end


end VPSP.RadialTwistFiniteRegularBranchQuotient

#print axioms VPSP.RadialTwistFiniteRegularBranchQuotient.regularBranchWeight_pos
#print axioms VPSP.RadialTwistFiniteRegularBranchQuotient.totalRegularBranchWeight_pos
#print axioms VPSP.RadialTwistFiniteRegularBranchQuotient.regularBranchPosteriorWeights_sum_one
#print axioms VPSP.RadialTwistFiniteRegularBranchQuotient.regularBranchVelocity_eq_weighted_average
#print axioms VPSP.RadialTwistFiniteRegularBranchQuotient.regularBranchConditionalResponse_eq_drift
#print axioms VPSP.RadialTwistFiniteRegularBranchQuotient.finiteBranchDenominator_tendsto
#print axioms VPSP.RadialTwistFiniteRegularBranchQuotient.finiteBranchNumerator_tendsto
#print axioms VPSP.RadialTwistFiniteRegularBranchQuotient.finiteRegularBranchVelocity_tendsto
#print axioms VPSP.RadialTwistFiniteRegularBranchQuotient.finiteRegularBranchVelocity_tendsto_of_conditionalResponse
#print axioms VPSP.RadialTwistFiniteRegularBranchQuotient.eventually_finiteBranchDenominator_pos
