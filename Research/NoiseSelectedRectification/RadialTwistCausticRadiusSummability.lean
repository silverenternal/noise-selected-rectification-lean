import Research.NoiseSelectedRectification.RadialTwistMidpointPosteriorVelocity
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A summable positive tail of midpoint caustic circles

For a positive twist strength, the nonnegative integer phases give an
explicit infinite family of genuine midpoint caustic squared radii.  This
file proves that the family is strictly separated and that its planar
Gaussian radial weights are summable.  It is one parent for a later sum of
single-circle tube asymptotics; it does not claim that this `ℕ`-tail
enumerates every positive caustic radius, nor does it interchange any limit
and infinite sum.
-/

namespace VPSP.RadialTwistCausticRadiusSummability

open Set
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistMidpointPosteriorVelocity

noncomputable section

/-- Squared radius associated with the odd phase `(2n+1)π`. -/
def positiveCausticRadiusSq (κ : ℝ) (n : ℕ) : ℝ :=
  4 + ((2 * (n : ℝ) + 1) * Real.pi) / κ

/-- The same phase parametrization on all integer phases. -/
def integerCausticRadiusSq (κ : ℝ) (n : ℤ) : ℝ :=
  4 + (((n : ℝ) * 2 + 1) * Real.pi) / κ

/-- Exact countable parametrization of the full nonnegative caustic set.  The
nonnegativity predicate is retained, so this is not an assertion that every
integer phase gives a physical radius. -/
theorem mem_midpointCausticRadiusSqSet_iff
    {κ R : ℝ} (hκ : κ ≠ 0) :
    R ∈ midpointCausticRadiusSqSet κ ↔
      0 ≤ R ∧ ∃ n : ℤ, R = integerCausticRadiusSq κ n := by
  constructor
  · rintro ⟨hR, n, hn⟩
    refine ⟨hR, n, ?_⟩
    unfold integerCausticRadiusSq
    unfold affineProfile at hn
    field_simp [hκ]
    nlinarith
  · rintro ⟨hR, n, rfl⟩
    refine ⟨hR, n, ?_⟩
    unfold integerCausticRadiusSq affineProfile
    field_simp [hκ]
    ring

theorem countable_midpointCausticRadiusSqSet
    {κ : ℝ} (hκ : κ ≠ 0) :
    (midpointCausticRadiusSqSet κ).Countable := by
  refine (Set.countable_range (integerCausticRadiusSq κ)).mono ?_
  intro R hR
  rcases (mem_midpointCausticRadiusSqSet_iff hκ).mp hR with ⟨_, n, hn⟩
  exact ⟨n, hn.symm⟩

/-- For positive twist strength, sufficiently negative integer phases have
negative squared radius and hence are nonphysical.  This is the quantitative
cutoff behind the finite-prefix/infinite-tail decomposition. -/
theorem exists_negativePhase_nonphysical_cutoff
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ N : ℕ, ∀ n : ℤ, n < -(N : ℤ) →
      integerCausticRadiusSq κ n < 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * κ / Real.pi + 1)
  refine ⟨N, ?_⟩
  intro n hn
  have hnReal : (n : ℝ) < -(N : ℝ) := by exact_mod_cast hn
  have hfrac : (2 * κ + Real.pi) / Real.pi < (N : ℝ) := by
    rw [show (2 * κ + Real.pi) / Real.pi =
      2 * κ / Real.pi + 1 by
        field_simp [ne_of_gt Real.pi_pos]]
    exact hN
  have hNpi : 2 * κ + Real.pi < (N : ℝ) * Real.pi :=
    (div_lt_iff₀ Real.pi_pos).mp hfrac
  have hnpi : (n : ℝ) * Real.pi < -(N : ℝ) * Real.pi :=
    mul_lt_mul_of_pos_right hnReal Real.pi_pos
  have hphase : ((n : ℝ) * 2 + 1) * Real.pi < -4 * κ := by
    nlinarith [Real.pi_pos]
  have hdiv : (((n : ℝ) * 2 + 1) * Real.pi) / κ < -4 := by
    rw [div_lt_iff₀ hκ]
    nlinarith
  unfold integerCausticRadiusSq
  linarith

/-- The physical negative-phase prefix is finite.  Together with the
nonnegative `ℕ` tail, this closes the cardinality part of the caustic-radius
decomposition without pretending that the set of circles itself is finite. -/
theorem finite_negative_physical_phase_set
    {κ : ℝ} (hκ : 0 < κ) :
    ({n : ℤ | n < 0 ∧ 0 ≤ integerCausticRadiusSq κ n} : Set ℤ).Finite := by
  obtain ⟨N, hN⟩ := exists_negativePhase_nonphysical_cutoff hκ
  refine (Set.finite_Icc (-(N : ℤ)) (-1)).subset ?_
  intro n hn
  have hlower : -(N : ℤ) ≤ n := by
    by_contra hnot
    have hncut : n < -(N : ℤ) := lt_of_not_ge hnot
    exact (not_lt_of_ge hn.2) (hN n hncut)
  have hnneg : n < 0 := hn.1
  have hupper : n ≤ -1 := by omega
  exact ⟨hlower, hupper⟩

theorem positiveCausticRadiusSq_ge_four
    {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    4 ≤ positiveCausticRadiusSq κ n := by
  unfold positiveCausticRadiusSq
  have hnum : 0 ≤ (2 * (n : ℝ) + 1) * Real.pi := by positivity
  have hdiv : 0 ≤ ((2 * (n : ℝ) + 1) * Real.pi) / κ :=
    div_nonneg hnum (le_of_lt hκ)
  linarith

/-- Every radius in the explicit positive tail is an actual caustic radius,
with the same integer phase used in the definition of the caustic set. -/
theorem positiveCausticRadiusSq_mem
    {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    positiveCausticRadiusSq κ n ∈ midpointCausticRadiusSqSet κ := by
  constructor
  · exact (show 0 ≤ positiveCausticRadiusSq κ n by
      linarith [positiveCausticRadiusSq_ge_four hκ n])
  · refine ⟨(n : ℤ), ?_⟩
    unfold affineProfile positiveCausticRadiusSq
    push_cast
    field_simp [ne_of_gt hκ]
    ring

/-- Consecutive positive caustic squared radii have the exact nonzero gap
`2π/κ`. -/
theorem positiveCausticRadiusSq_succ_sub
    {κ : ℝ} (hκ : κ ≠ 0) (n : ℕ) :
    positiveCausticRadiusSq κ (n + 1) - positiveCausticRadiusSq κ n =
      2 * Real.pi / κ := by
  unfold positiveCausticRadiusSq
  push_cast
  field_simp [hκ]
  ring

theorem strictMono_positiveCausticRadiusSq
    {κ : ℝ} (hκ : 0 < κ) :
    StrictMono (positiveCausticRadiusSq κ) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hgap : 0 < 2 * Real.pi / κ := by positivity
  have heq := positiveCausticRadiusSq_succ_sub (ne_of_gt hκ) n
  linarith

/-- The Gaussian source mass along the positive caustic tail is a geometric
series after the exact affine-in-`n` exponent is exposed. -/
theorem summable_exp_neg_positiveCausticRadiusSq_half
    {κ : ℝ} (hκ : 0 < κ) :
    Summable (fun n : ℕ =>
      Real.exp (-(positiveCausticRadiusSq κ n) / 2)) := by
  have hc : -Real.pi / κ < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) hκ
  have hs : Summable (fun n : ℕ => Real.exp ((n : ℝ) * (-Real.pi / κ))) :=
    Real.summable_exp_nat_mul_iff.mpr hc
  have hscaled := hs.mul_left (Real.exp (-2 - Real.pi / (2 * κ)))
  refine hscaled.congr ?_
  intro n
  rw [← Real.exp_add]
  congr 1
  unfold positiveCausticRadiusSq
  field_simp [ne_of_gt hκ]
  ring

/-- The radius-denominator factor appearing in the candidate single-circle
coefficient is retained here, rather than discarded after proving only source
mass summability. -/
def positiveCausticGaussianCoefficient (κ : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(positiveCausticRadiusSq κ n) / 2) /
    (κ * Real.sqrt (positiveCausticRadiusSq κ n))

theorem norm_positiveCausticGaussianCoefficient_le
    {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    ‖positiveCausticGaussianCoefficient κ n‖ ≤
      Real.exp (-(positiveCausticRadiusSq κ n) / 2) / (2 * κ) := by
  let R := positiveCausticRadiusSq κ n
  have hR : 4 ≤ R := positiveCausticRadiusSq_ge_four hκ n
  have hR0 : 0 ≤ R := by linarith
  have hsqrt : 2 ≤ Real.sqrt R := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hdenLeft : 0 < κ * Real.sqrt R := by
    have : 0 < Real.sqrt R := by linarith
    positivity
  have hdenRight : 0 < 2 * κ := by positivity
  have hE : 0 ≤ Real.exp (-R / 2) := Real.exp_nonneg _
  have hdiv :
      Real.exp (-R / 2) / (κ * Real.sqrt R) ≤
        Real.exp (-R / 2) / (2 * κ) := by
    rw [div_le_div_iff₀ hdenLeft hdenRight]
    apply mul_le_mul_of_nonneg_left _ hE
    calc
      2 * κ ≤ Real.sqrt R * κ := mul_le_mul_of_nonneg_right hsqrt hκ.le
      _ = κ * Real.sqrt R := by ring
  simpa [positiveCausticGaussianCoefficient, R, Real.norm_eq_abs,
    abs_of_nonneg, hκ.le, Real.sqrt_nonneg] using hdiv

/-- Consequently, the full Gaussian-over-normal-derivative coefficient is
absolutely summable on the explicit positive caustic tail. -/
theorem summable_positiveCausticGaussianCoefficient
    {κ : ℝ} (hκ : 0 < κ) :
    Summable (positiveCausticGaussianCoefficient κ) := by
  have hbase := summable_exp_neg_positiveCausticRadiusSq_half hκ
  have hmajorant : Summable (fun n : ℕ =>
      Real.exp (-(positiveCausticRadiusSq κ n) / 2) / (2 * κ)) :=
    hbase.div_const (2 * κ)
  exact hmajorant.of_norm_bounded
    (norm_positiveCausticGaussianCoefficient_le hκ)

/-- A full integer-indexed coefficient, set to zero at nonpositive squared
radii.  The zero convention removes the degenerate radius-zero phase from the
circle series instead of dividing by its normal derivative. -/
def physicalCausticGaussianCoefficient (κ : ℝ) (n : ℤ) : ℝ :=
  let R := integerCausticRadiusSq κ n
  if 0 < R then Real.exp (-R / 2) / (κ * Real.sqrt R) else 0

theorem integerCausticRadiusSq_ofNat
    (κ : ℝ) (n : ℕ) :
    integerCausticRadiusSq κ (n : ℤ) = positiveCausticRadiusSq κ n := by
  simp [integerCausticRadiusSq, positiveCausticRadiusSq]
  ring

theorem physicalCausticGaussianCoefficient_ofNat
    {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    physicalCausticGaussianCoefficient κ (n : ℤ) =
      positiveCausticGaussianCoefficient κ n := by
  have hR : 0 < positiveCausticRadiusSq κ n := by
    linarith [positiveCausticRadiusSq_ge_four hκ n]
  simp [physicalCausticGaussianCoefficient,
    integerCausticRadiusSq_ofNat, hR, positiveCausticGaussianCoefficient]

theorem summable_physicalCausticGaussianCoefficient_neg
    {κ : ℝ} (hκ : 0 < κ) :
    Summable (fun n : ℕ =>
      physicalCausticGaussianCoefficient κ (-(n : ℤ))) := by
  obtain ⟨N, hN⟩ := exists_negativePhase_nonphysical_cutoff hκ
  apply summable_of_hasFiniteSupport
  refine (Set.finite_Iic N).subset ?_
  intro n hnSupport
  by_contra hnle
  have hNlt : N < n := Nat.lt_of_not_ge hnle
  have hcast : (N : ℤ) < (n : ℤ) := by exact_mod_cast hNlt
  have hInt : -(n : ℤ) < -(N : ℤ) := by omega
  have hRneg := hN (-(n : ℤ)) hInt
  have hzero : physicalCausticGaussianCoefficient κ (-(n : ℤ)) = 0 := by
    simp [physicalCausticGaussianCoefficient, not_lt_of_ge hRneg.le]
  exact hnSupport hzero

/-- The coefficient series over every physical integer phase is absolutely
summable: the negative side has finite support, while the nonnegative side is
the proved Gaussian geometric tail. -/
theorem summable_physicalCausticGaussianCoefficient
    {κ : ℝ} (hκ : 0 < κ) :
    Summable (physicalCausticGaussianCoefficient κ) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · exact (summable_positiveCausticGaussianCoefficient hκ).congr
      (fun n => (physicalCausticGaussianCoefficient_ofNat hκ n).symm)
  · exact summable_physicalCausticGaussianCoefficient_neg hκ

theorem physicalCausticGaussianCoefficient_nonneg
    {κ : ℝ} (hκ : 0 < κ) (n : ℤ) :
    0 ≤ physicalCausticGaussianCoefficient κ n := by
  simp only [physicalCausticGaussianCoefficient]
  split_ifs with hR
  · have hsqrt : 0 < Real.sqrt (integerCausticRadiusSq κ n) :=
      Real.sqrt_pos.2 hR
    positivity
  · exact le_rfl

theorem physicalCausticGaussianCoefficient_zeroPhase_pos
    {κ : ℝ} (hκ : 0 < κ) :
    0 < physicalCausticGaussianCoefficient κ 0 := by
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl,
    physicalCausticGaussianCoefficient_ofNat hκ]
  unfold positiveCausticGaussianCoefficient
  have hR : 0 < positiveCausticRadiusSq κ 0 := by
    linarith [positiveCausticRadiusSq_ge_four hκ 0]
  have hsqrt : 0 < Real.sqrt (positiveCausticRadiusSq κ 0) :=
    Real.sqrt_pos.2 hR
  positivity

/-- The calibrated full caustic coefficient series is not merely summable: it
has strictly positive total mass. -/
theorem tsum_physicalCausticGaussianCoefficient_pos
    {κ : ℝ} (hκ : 0 < κ) :
    0 < ∑' n : ℤ, physicalCausticGaussianCoefficient κ n := by
  exact (summable_physicalCausticGaussianCoefficient hκ).tsum_pos
    (physicalCausticGaussianCoefficient_nonneg hκ) 0
    (physicalCausticGaussianCoefficient_zeroPhase_pos hκ)

/-- The fully normalized candidate total corresponding to
`2*sqrt(2π)*rho(r)/(κr)` on each physical circle.  This is a rigorously finite
positive scalar series; identifying it with the rescaled actual denominator
still requires the prelimit tube/complement theorem. -/
def fullCausticCandidateTotal (κ : ℝ) : ℝ :=
  2 * Real.sqrt (2 * Real.pi) * (2 * Real.pi)⁻¹ *
    ∑' n : ℤ, physicalCausticGaussianCoefficient κ n

theorem fullCausticCandidateTotal_pos
    {κ : ℝ} (hκ : 0 < κ) :
    0 < fullCausticCandidateTotal κ := by
  unfold fullCausticCandidateTotal
  have hsqrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hinv : 0 < (2 * Real.pi)⁻¹ := inv_pos.mpr (by positivity)
  have hsum := tsum_physicalCausticGaussianCoefficient_pos hκ
  positivity

end

end VPSP.RadialTwistCausticRadiusSummability

#print axioms VPSP.RadialTwistCausticRadiusSummability.positiveCausticRadiusSq_mem
#print axioms VPSP.RadialTwistCausticRadiusSummability.countable_midpointCausticRadiusSqSet
#print axioms VPSP.RadialTwistCausticRadiusSummability.exists_negativePhase_nonphysical_cutoff
#print axioms VPSP.RadialTwistCausticRadiusSummability.finite_negative_physical_phase_set
#print axioms VPSP.RadialTwistCausticRadiusSummability.strictMono_positiveCausticRadiusSq
#print axioms VPSP.RadialTwistCausticRadiusSummability.summable_exp_neg_positiveCausticRadiusSq_half
#print axioms VPSP.RadialTwistCausticRadiusSummability.summable_positiveCausticGaussianCoefficient
#print axioms VPSP.RadialTwistCausticRadiusSummability.summable_physicalCausticGaussianCoefficient
#print axioms VPSP.RadialTwistCausticRadiusSummability.tsum_physicalCausticGaussianCoefficient_pos
#print axioms VPSP.RadialTwistCausticRadiusSummability.fullCausticCandidateTotal_pos
