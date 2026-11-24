import Mathlib

/-!
# Finite stratified Gaussian posterior codimension selection

This file isolates the finite algebraic selection law behind the comparison of
regular point fibres and clean critical circles.  A stratum `i` has a positive
finite coefficient `coefficient i` and Gaussian contribution

`coefficient i * epsilon ^ (codimension i - ambientDimension)`.

After the common smallest-codimension power is removed, the normalized
posterior is a finite quotient of nonnegative natural powers of `epsilon`.
Consequently the smallest normal codimension survives, equal-codimension
strata mix in proportion to their coefficients, and every higher-codimension
stratum vanishes.

This is deliberately only a finite asymptotic algebra theorem.  It does not
assert Morse--Bott coordinates, identify geometric coefficients, prove a
Gaussian localization formula, or justify a countable-stratum limit.
-/

namespace VPSP.FiniteStratifiedGaussianPosteriorSelection

open Filter Topology
open scoped BigOperators

noncomputable section

/-- Finite Gaussian stratum data after geometric localization has already
identified a positive finite leading coefficient on every stratum. -/
structure FiniteStratifiedData (ι : Type*) [Fintype ι] where
  ambientDimension : ℕ
  minimumCodimension : ℕ
  codimension : ι → ℕ
  coefficient : ι → ℝ
  minimum_le : ∀ i, minimumCodimension ≤ codimension i
  minimum_attained : ∃ i, codimension i = minimumCodimension
  coefficient_pos : ∀ i, 0 < coefficient i

variable {ι : Type*} [Fintype ι]

/-- The contribution with the dimension-dependent integer Gaussian power
retained explicitly.  Negative powers are permitted when the stratum has
codimension below the ambient dimension. -/
def rawContribution (data : FiniteStratifiedData ι) (ε : ℝ) (i : ι) : ℝ :=
  data.coefficient i *
    ε ^ ((data.codimension i : ℤ) - (data.ambientDimension : ℤ))

def rawTotal (data : FiniteStratifiedData ι) (ε : ℝ) : ℝ :=
  ∑ i, rawContribution data ε i

def rawPosteriorWeight (data : FiniteStratifiedData ι) (ε : ℝ) (i : ι) : ℝ :=
  rawContribution data ε i / rawTotal data ε

/-- Removing the common `epsilon^(minimumCodimension-ambientDimension)`
leaves a natural power.  This is the stable form used in the limit proof. -/
def relativeContribution (data : FiniteStratifiedData ι) (ε : ℝ) (i : ι) : ℝ :=
  data.coefficient i * ε ^ (data.codimension i - data.minimumCodimension)

def relativeTotal (data : FiniteStratifiedData ι) (ε : ℝ) : ℝ :=
  ∑ i, relativeContribution data ε i

def relativePosteriorWeight
    (data : FiniteStratifiedData ι) (ε : ℝ) (i : ι) : ℝ :=
  relativeContribution data ε i / relativeTotal data ε

/-- The total coefficient of all strata at minimal normal codimension. -/
def leadingCoefficient (data : FiniteStratifiedData ι) : ℝ :=
  ∑ i, if data.codimension i = data.minimumCodimension then
    data.coefficient i else 0

/-- The selected limiting probability of a stratum. -/
def selectedWeight (data : FiniteStratifiedData ι) (i : ι) : ℝ :=
  if data.codimension i = data.minimumCodimension then
    data.coefficient i / leadingCoefficient data else 0

theorem leadingCoefficient_pos (data : FiniteStratifiedData ι) :
    0 < leadingCoefficient data := by
  obtain ⟨i, hi⟩ := data.minimum_attained
  unfold leadingCoefficient
  apply Finset.sum_pos'
  · intro j _hj
    split_ifs
    · exact (data.coefficient_pos j).le
    · exact le_rfl
  · refine ⟨i, Finset.mem_univ i, ?_⟩
    simp [hi, data.coefficient_pos i]

/-- Exact extraction of the common dimension-dependent power. -/
theorem rawContribution_eq_common_mul_relative
    (data : FiniteStratifiedData ι) {ε : ℝ} (hε : ε ≠ 0) (i : ι) :
    rawContribution data ε i =
      ε ^ ((data.minimumCodimension : ℤ) - (data.ambientDimension : ℤ)) *
        relativeContribution data ε i := by
  unfold rawContribution relativeContribution
  have hminimum := data.minimum_le i
  have hsubcast :
      ((data.codimension i - data.minimumCodimension : ℕ) : ℤ) =
        (data.codimension i : ℤ) - (data.minimumCodimension : ℤ) := by
    exact Int.ofNat_sub hminimum
  have hcodim :
      ((data.codimension i : ℤ) - (data.ambientDimension : ℤ)) =
        ((data.minimumCodimension : ℤ) - (data.ambientDimension : ℤ)) +
          ((data.codimension i - data.minimumCodimension : ℕ) : ℤ) := by
    rw [hsubcast]
    ring
  rw [hcodim, zpow_add₀ hε, zpow_natCast]
  ring

theorem rawTotal_eq_common_mul_relative
    (data : FiniteStratifiedData ι) {ε : ℝ} (hε : ε ≠ 0) :
    rawTotal data ε =
      ε ^ ((data.minimumCodimension : ℤ) - (data.ambientDimension : ℤ)) *
        relativeTotal data ε := by
  simp_rw [rawTotal, relativeTotal,
    rawContribution_eq_common_mul_relative data hε, Finset.mul_sum]

theorem relativeContribution_pos
    (data : FiniteStratifiedData ι) {ε : ℝ} (hε : 0 < ε) (i : ι) :
    0 < relativeContribution data ε i := by
  unfold relativeContribution
  exact mul_pos (data.coefficient_pos i) (pow_pos hε _)

theorem relativeTotal_pos
    (data : FiniteStratifiedData ι) [Nonempty ι] {ε : ℝ} (hε : 0 < ε) :
    0 < relativeTotal data ε := by
  unfold relativeTotal
  exact Finset.sum_pos (fun i _hi => relativeContribution_pos data hε i)
    Finset.univ_nonempty

/-- At every positive scale the original dimension-dependent quotient is
exactly the quotient after common-power cancellation. -/
theorem rawPosteriorWeight_eq_relativePosteriorWeight
    (data : FiniteStratifiedData ι) [Nonempty ι]
    {ε : ℝ} (hε : 0 < ε) (i : ι) :
    rawPosteriorWeight data ε i = relativePosteriorWeight data ε i := by
  have hε0 : ε ≠ 0 := ne_of_gt hε
  have hcommon :
      ε ^ ((data.minimumCodimension : ℤ) - (data.ambientDimension : ℤ)) ≠ 0 :=
    zpow_ne_zero _ hε0
  have hrelative : relativeTotal data ε ≠ 0 :=
    ne_of_gt (relativeTotal_pos data hε)
  rw [rawPosteriorWeight, relativePosteriorWeight,
    rawContribution_eq_common_mul_relative data hε0,
    rawTotal_eq_common_mul_relative data hε0]
  field_simp

theorem relativeContribution_tendsto
    (data : FiniteStratifiedData ι) (i : ι) :
    Tendsto (fun ε : ℝ => relativeContribution data ε i)
      (𝓝[>] (0 : ℝ))
      (𝓝 (if data.codimension i = data.minimumCodimension then
        data.coefficient i else 0)) := by
  by_cases hi : data.codimension i = data.minimumCodimension
  · simp [relativeContribution, hi]
  · have hlt : data.minimumCodimension < data.codimension i :=
      lt_of_le_of_ne (data.minimum_le i) (Ne.symm hi)
    have hsub : 0 < data.codimension i - data.minimumCodimension :=
      Nat.sub_pos_of_lt hlt
    have hpow :
        Tendsto
          (fun ε : ℝ => ε ^ (data.codimension i - data.minimumCodimension))
          (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have hfull :
          Tendsto
            (fun ε : ℝ => ε ^ (data.codimension i - data.minimumCodimension))
            (𝓝 (0 : ℝ))
            (𝓝 ((0 : ℝ) ^ (data.codimension i - data.minimumCodimension))) :=
        continuousAt_id.pow (data.codimension i - data.minimumCodimension)
      simpa only [nhdsWithin, zero_pow hsub.ne'] using
        hfull.mono_left inf_le_left
    simpa [relativeContribution, hi] using
      (tendsto_const_nhds.mul hpow :
        Tendsto
          (fun ε : ℝ => data.coefficient i *
            ε ^ (data.codimension i - data.minimumCodimension))
          (𝓝[>] (0 : ℝ)) (𝓝 (data.coefficient i * 0)))

theorem relativeTotal_tendsto_leadingCoefficient
    (data : FiniteStratifiedData ι) :
    Tendsto (relativeTotal data) (𝓝[>] (0 : ℝ))
      (𝓝 (leadingCoefficient data)) := by
  unfold relativeTotal leadingCoefficient
  exact tendsto_finsetSum Finset.univ
    (fun i _hi => relativeContribution_tendsto data i)

/-- **Finite codimension selection.**  Smallest-normal-codimension strata
dominate; strata tied at that codimension mix by normalized positive
coefficients; every higher-codimension stratum has limiting weight zero. -/
theorem posteriorWeight_tendsto_selectedWeight
    (data : FiniteStratifiedData ι) [Nonempty ι] (i : ι) :
    Tendsto (fun ε : ℝ => rawPosteriorWeight data ε i)
      (𝓝[>] (0 : ℝ)) (𝓝 (selectedWeight data i)) := by
  have hraw_relative :
      (fun ε : ℝ => rawPosteriorWeight data ε i) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun ε : ℝ => relativePosteriorWeight data ε i) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact rawPosteriorWeight_eq_relativePosteriorWeight data hε i
  have hquotient :=
    (relativeContribution_tendsto data i).div
      (relativeTotal_tendsto_leadingCoefficient data)
      (ne_of_gt (leadingCoefficient_pos data))
  by_cases hi : data.codimension i = data.minimumCodimension
  · simpa [relativePosteriorWeight, selectedWeight, hi] using
      hquotient.congr' hraw_relative.symm
  · simpa [relativePosteriorWeight, selectedWeight, hi] using
      hquotient.congr' hraw_relative.symm

/-- The limiting weights form a probability vector. -/
theorem sum_selectedWeight (data : FiniteStratifiedData ι) :
    ∑ i, selectedWeight data i = 1 := by
  have hlead : leadingCoefficient data ≠ 0 :=
    ne_of_gt (leadingCoefficient_pos data)
  unfold selectedWeight
  calc
    (∑ i, if data.codimension i = data.minimumCodimension then
        data.coefficient i / leadingCoefficient data else 0) =
        (∑ i, if data.codimension i = data.minimumCodimension then
          data.coefficient i else 0) / leadingCoefficient data := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _hi
      split_ifs <;> simp
    _ = leadingCoefficient data / leadingCoefficient data := by
      rfl
    _ = 1 := div_self hlead

/-! ## The midpoint circle and a regular point in one finite language -/

/-- `false` denotes a clean critical circle with normal codimension one;
`true` denotes a regular isolated point with normal codimension two.  The
ambient source is planar. -/
def circlePointData
    (circleCoefficient regularPointCoefficient : ℝ)
    (hcircle : 0 < circleCoefficient)
    (hregular : 0 < regularPointCoefficient) :
    FiniteStratifiedData Bool where
  ambientDimension := 2
  minimumCodimension := 1
  codimension
    | false => 1
    | true => 2
  coefficient
    | false => circleCoefficient
    | true => regularPointCoefficient
  minimum_le
    | false => by norm_num
    | true => by norm_num
  minimum_attained := ⟨false, rfl⟩
  coefficient_pos
    | false => hcircle
    | true => hregular

/-- In the finite two-stratum comparison, the codimension-one circle carries
all limiting posterior mass and the codimension-two regular point disappears.
The theorem assumes the two positive coefficients have already been obtained
from valid local Gaussian asymptotics. -/
theorem circle_dominates_regular_point
    {circleCoefficient regularPointCoefficient : ℝ}
    (hcircle : 0 < circleCoefficient)
    (hregular : 0 < regularPointCoefficient) :
    Tendsto
        (fun ε : ℝ => rawPosteriorWeight
          (circlePointData circleCoefficient regularPointCoefficient hcircle hregular)
          ε false)
        (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) ∧
      Tendsto
        (fun ε : ℝ => rawPosteriorWeight
          (circlePointData circleCoefficient regularPointCoefficient hcircle hregular)
          ε true)
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  constructor
  · simpa [selectedWeight, leadingCoefficient, circlePointData,
      Fintype.sum_bool, ne_of_gt hcircle] using
      posteriorWeight_tendsto_selectedWeight
        (circlePointData circleCoefficient regularPointCoefficient hcircle hregular) false
  · simpa [selectedWeight, circlePointData] using
      posteriorWeight_tendsto_selectedWeight
        (circlePointData circleCoefficient regularPointCoefficient hcircle hregular) true

/-! ## Removed-hypothesis witness: a zero leading coefficient -/

def zeroLeadingCodimension : Bool → ℕ
  | false => 1
  | true => 2

def zeroLeadingCoefficient : Bool → ℝ
  | false => 0
  | true => 1

/-- If the coefficient at the smallest declared codimension is allowed to be
zero, the next codimension can carry all posterior mass.  Thus positivity on
the actual minimal layer is not cosmetic. -/
theorem zero_leading_coefficient_allows_higher_codimension_selection
    {ε : ℝ} (hε : 0 < ε) :
    let relative (i : Bool) :=
      zeroLeadingCoefficient i * ε ^ (zeroLeadingCodimension i - 1)
    relative true / (∑ i, relative i) = 1 := by
  dsimp [zeroLeadingCoefficient, zeroLeadingCodimension]
  have hε0 : ε ≠ 0 := ne_of_gt hε
  norm_num [Fintype.sum_bool, hε0]

end

end VPSP.FiniteStratifiedGaussianPosteriorSelection

#print axioms VPSP.FiniteStratifiedGaussianPosteriorSelection.posteriorWeight_tendsto_selectedWeight
#print axioms VPSP.FiniteStratifiedGaussianPosteriorSelection.sum_selectedWeight
#print axioms VPSP.FiniteStratifiedGaussianPosteriorSelection.circle_dominates_regular_point
#print axioms VPSP.FiniteStratifiedGaussianPosteriorSelection.zero_leading_coefficient_allows_higher_codimension_selection
