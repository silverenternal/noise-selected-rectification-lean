import Research.NoiseSelectedRectification.P1TwoVariableTubeJacobian
import Research.NoiseSelectedRectification.P1GaussianNormalProfile
import Research.NoiseSelectedRectification.P1TwoVariableTubeNormalEnvelope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# A nonlinear clean tube with a residual-coordinate Jacobian

This is a concrete test of the factor that matters in P1: the Jacobian is
not one and varies along the clean fibre.  For

`F(x,y) = exp(-x) * y`,

the zero fibre is the `x`-axis and the **residual-coordinate** chart

`Psi(s,v) = (s, exp(s) * v)`

has normal residual exactly `v`, chart determinant `exp(s)`, and physical
normal derivative `exp(-s)`.  It is deliberately **not** a
Hausdorff-normalized physical-normal chart: its zero-normal Jacobian is
`exp(s)`.  In the physical normal coordinate `(s,h)` the chart Jacobian is
one and `F(s,h)=exp(-s)h`; the equality
`det(D Psi)(s,0)=1/J_normal(s)` verifies that both descriptions yield the
same literal `pi / J` fibre coefficient.  This is a verified coordinate-
conversion instance, not a claim that arbitrary countable fibres have such a
global chart.
-/

namespace VPSP.P1VariableJacobianTubeChart

open MeasureTheory Set

noncomputable section

/-- A nonlinear forward map whose clean normal scale changes along its fibre. -/
def exponentialForward (x : ℝ × ℝ) : ℝ :=
  Real.exp (-x.1) * x.2

/-- Residual-normal coordinates with a nonconstant chart determinant.
They should not be inserted directly into the Hausdorff-normalized chart
slot of P1 without retaining their `j_Psi(s,0)` factor. -/
def exponentialTubeCoordinate (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1, Real.exp z.1 * z.2)

/-- Explicit inverse of the variable-Jacobian tube chart. -/
def exponentialTubeInverse (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1, Real.exp (-x.1) * x.2)

private theorem exp_neg_mul_exp (s : ℝ) :
    Real.exp (-s) * Real.exp s = 1 := by
  rw [← Real.exp_add]
  ring_nf
  exact Real.exp_zero

private theorem exp_mul_exp_neg (s : ℝ) :
    Real.exp s * Real.exp (-s) = 1 := by
  rw [mul_comm]
  exact exp_neg_mul_exp s

theorem exponentialForward_tubeCoordinate (z : ℝ × ℝ) :
    exponentialForward (exponentialTubeCoordinate z) = z.2 := by
  unfold exponentialForward exponentialTubeCoordinate
  change Real.exp (-z.1) * (Real.exp z.1 * z.2) = z.2
  rw [← mul_assoc, exp_neg_mul_exp]
  simp

theorem exponentialTubeCoordinate_inverse (x : ℝ × ℝ) :
    exponentialTubeCoordinate (exponentialTubeInverse x) = x := by
  apply Prod.ext
  · rfl
  · unfold exponentialTubeCoordinate exponentialTubeInverse
    change Real.exp x.1 * (Real.exp (-x.1) * x.2) = x.2
    rw [← mul_assoc, exp_mul_exp_neg]
    simp

theorem exponentialTubeInverse_coordinate (z : ℝ × ℝ) :
    exponentialTubeInverse (exponentialTubeCoordinate z) = z := by
  apply Prod.ext
  · rfl
  · unfold exponentialTubeCoordinate exponentialTubeInverse
    change Real.exp (-z.1) * (Real.exp z.1 * z.2) = z.2
    rw [← mul_assoc, exp_neg_mul_exp]
    simp

theorem exponentialTubeCoordinate_bijective : Function.Bijective exponentialTubeCoordinate := by
  constructor
  · intro a b hab
    have hfirst : a.1 = b.1 := by
      simpa [exponentialTubeCoordinate] using congrArg Prod.fst hab
    have hsecond : Real.exp a.1 * a.2 = Real.exp b.1 * b.2 := by
      simpa [exponentialTubeCoordinate] using congrArg Prod.snd hab
    apply Prod.ext hfirst
    rw [hfirst] at hsecond
    exact (mul_left_cancel₀ (ne_of_gt (Real.exp_pos b.1)) hsecond)
  · intro x
    exact ⟨exponentialTubeInverse x, exponentialTubeCoordinate_inverse x⟩

/-- The actual Fréchet derivative of the variable-Jacobian chart. -/
def exponentialTubeCoordinateDerivative (z : ℝ × ℝ) :
    ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![1, 0; Real.exp z.1 * z.2, Real.exp z.1]).toContinuousLinearMap

theorem hasFDerivAt_exponentialTubeCoordinate (z : ℝ × ℝ) :
    HasFDerivAt exponentialTubeCoordinate (exponentialTubeCoordinateDerivative z) z := by
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd
  have hexp := (Real.hasDerivAt_exp z.1).comp_hasFDerivAt z hfst
  have hsecond := hexp.mul hsnd
  unfold exponentialTubeCoordinate exponentialTubeCoordinateDerivative
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert HasFDerivAt.prodMk hfst hsecond using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro w
  apply Prod.ext
  · simp
  · simp
    ring

/-- The chart determinant is genuinely nonconstant along the fibre. -/
theorem exponentialTubeCoordinateDerivative_det (z : ℝ × ℝ) :
    (exponentialTubeCoordinateDerivative z).det = Real.exp z.1 := by
  unfold exponentialTubeCoordinateDerivative
  rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two_of]
  ring

theorem exponentialTubeCoordinateDerivative_det_pos (z : ℝ × ℝ) :
    0 < (exponentialTubeCoordinateDerivative z).det := by
  rw [exponentialTubeCoordinateDerivative_det]
  exact Real.exp_pos _

/-- The zero fibre has normal derivative `exp(-s)`, so its reciprocal exactly
matches the chart determinant. This is the concrete `1 / J_normal` identity
needed by the proposed intrinsic complexity. -/
theorem reciprocal_normalScale_eq_chartJacobian (s : ℝ) :
    (Real.exp (-s))⁻¹ =
      (exponentialTubeCoordinateDerivative (s, 0)).det := by
  rw [exponentialTubeCoordinateDerivative_det, Real.exp_neg]
  exact inv_inv _

/-- Unnormalized standard-Gaussian prior density restricted to the zero
fibre. The omitted global normalization is constant across all strata. -/
def gaussianPriorOnExponentialFibre (s : ℝ) : ℝ :=
  Real.exp (-(s ^ 2) / 2)

/-- The exact codimension-one normal Jacobian of `exponentialForward` on its
clean zero fibre. -/
def exponentialNormalJacobian (s : ℝ) : ℝ :=
  Real.exp (-s)

/-- The literal Gaussian `pi / J_normal` factor that a clean-fibre limit
must integrate along this noncompact fibre. -/
def exponentialFibreComplexity (s : ℝ) : ℝ :=
  Real.exp s * Real.exp (-(s ^ 2) / 2)

theorem exponentialFibreComplexity_eq_prior_div_normalJacobian (s : ℝ) :
    exponentialFibreComplexity s =
      gaussianPriorOnExponentialFibre s / exponentialNormalJacobian s := by
  unfold exponentialFibreComplexity gaussianPriorOnExponentialFibre
    exponentialNormalJacobian
  apply (eq_div_iff (ne_of_gt (Real.exp_pos (-s)))).mpr
  calc
    (Real.exp s * Real.exp (-(s ^ 2) / 2)) * Real.exp (-s) =
        (Real.exp s * Real.exp (-s)) * Real.exp (-(s ^ 2) / 2) := by ring
    _ = Real.exp (-(s ^ 2) / 2) := by
      rw [exp_mul_exp_neg]
      simp

/-- Completing the square displays the nonconstant `pi / J_normal` factor as
a translated integrable Gaussian; it is not a supplied branch envelope. -/
theorem exponentialFibreComplexity_eq_shiftedGaussian (s : ℝ) :
    exponentialFibreComplexity s =
      Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (s - 1) ^ 2) := by
  unfold exponentialFibreComplexity
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- The actual nonconstant `pi / J_normal` coefficient is integrable on the
noncompact fibre. This is the positive weighted-tangential input that the
P1 complexity condition asks a general geometry theorem to recognize. -/
theorem integrable_exponentialFibreComplexity :
    Integrable exponentialFibreComplexity volume := by
  have hbase : Integrable (fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  let g : ℝ → ℝ := fun u => Real.exp (-(1 / 2 : ℝ) * u ^ 2)
  have hpres := measurePreserving_add_left volume (-1 : ℝ)
  have hshift : Integrable (g ∘ fun s : ℝ => -1 + s) :=
    (hpres.integrable_comp hbase.aestronglyMeasurable).mpr hbase
  have hscaled : Integrable (fun s : ℝ =>
      Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (s - 1) ^ 2)) volume := by
    simpa only [g, Function.comp_apply, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      hshift.const_mul (Real.exp (1 / 2 : ℝ))
  have hfun : exponentialFibreComplexity =
      fun s : ℝ => Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (s - 1) ^ 2) := by
    funext s
    exact exponentialFibreComplexity_eq_shiftedGaussian s
  rw [hfun]
  exact hscaled

/-- A Gaussian fibre density with an arbitrary derived linear chart cost. -/
def exponentialLinearGaussian (c s : ℝ) : ℝ :=
  Real.exp (c * s) * Real.exp (-(s ^ 2) / 2)

/-- Completing the square proves integrability of every polynomially
exponentiated inverse-normal-scale cost against the actual Gaussian prior. -/
theorem exponentialLinearGaussian_eq_shiftedGaussian (c s : ℝ) :
    exponentialLinearGaussian c s =
      Real.exp (c ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * (s - c) ^ 2) := by
  unfold exponentialLinearGaussian
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem integrable_exponentialLinearGaussian (c : ℝ) :
    Integrable (exponentialLinearGaussian c) volume := by
  have hbase : Integrable (fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  let g : ℝ → ℝ := fun u => Real.exp (-(1 / 2 : ℝ) * u ^ 2)
  have hpres := measurePreserving_add_left volume (-c)
  have hshift : Integrable (g ∘ fun s : ℝ => -c + s) :=
    (hpres.integrable_comp hbase.aestronglyMeasurable).mpr hbase
  have hscaled : Integrable (fun s : ℝ =>
      Real.exp (c ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * (s - c) ^ 2)) volume := by
    simpa only [g, Function.comp_apply, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      hshift.const_mul (Real.exp (c ^ 2 / 2))
  have hfun : exponentialLinearGaussian c =
      fun s : ℝ => Real.exp (c ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * (s - c) ^ 2) := by
    funext s
    exact exponentialLinearGaussian_eq_shiftedGaussian c s
  rw [hfun]
  exact hscaled

/-- In ambient normal displacement `h`, the nonlinear map is exactly a
rank-one normal linear map with scale `exp(-s)`; no Taylor remainder is hidden. -/
theorem exponentialForward_ambient_normal_exact (s h : ℝ) :
    exponentialForward (s, h) = exponentialNormalJacobian s * h := by
  rfl

/-- The safe effective normal radius obtained from the exact zero remainder
and normal scale `a=exp(-s)`: `a / (2 * (0 + 1))`. -/
def exponentialExactEffectiveRadius (s : ℝ) : ℝ := exponentialNormalJacobian s / 2

def exponentialExactChartDistortion (_s : ℝ) : ℝ := 1

def exponentialExactOverlap (_s : ℝ) : ℝ := 1

def exponentialExactRemainder (_s : ℝ) : ℝ := 0

theorem exponentialExactEffectiveRadius_eq_normal_formula (s : ℝ) :
    exponentialExactEffectiveRadius s =
      exponentialNormalJacobian s / (2 * (exponentialExactRemainder s + 1)) := by
  simp [exponentialExactEffectiveRadius, exponentialExactRemainder]

theorem exponentialExactChartDistortion_one (s : ℝ) :
    exponentialExactChartDistortion s = 1 := rfl

theorem exponentialExactOverlap_one (s : ℝ) : exponentialExactOverlap s = 1 := rfl

/-- The source Gaussian divided by its fibre value is at most one on every
literal ambient normal window. Equality at `h=0` makes the exact identity-chart
source distortion equal to one. -/
theorem exponentialAmbientPrior_ratio_le_one (s h : ℝ) :
    Real.exp (-(s ^ 2 + h ^ 2) / 2) /
        gaussianPriorOnExponentialFibre s ≤ 1 := by
  have hprior : gaussianPriorOnExponentialFibre s = Real.exp (-(s ^ 2) / 2) := rfl
  rw [hprior]
  have hpositive : 0 < Real.exp (-(s ^ 2) / 2) := Real.exp_pos _
  rw [div_le_iff₀ hpositive]
  have hsplit : Real.exp (-(s ^ 2 + h ^ 2) / 2) =
      Real.exp (-(s ^ 2) / 2) * Real.exp (-(h ^ 2) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit]
  have hkernel : Real.exp (-(h ^ 2) / 2) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg h])
  nlinarith [mul_le_mul_of_nonneg_left hkernel (Real.exp_nonneg (-(s ^ 2) / 2))]

theorem exponentialAmbientPrior_ratio_at_zero (s : ℝ) :
    Real.exp (-(s ^ 2 + 0 ^ 2) / 2) /
        gaussianPriorOnExponentialFibre s = 1 := by
  simp [gaussianPriorOnExponentialFibre]

/-- The literal source-to-fibre ratio in the ambient identity normal chart. -/
def exponentialAmbientPriorRatio (s h : ℝ) : ℝ :=
  Real.exp (-(s ^ 2 + h ^ 2) / 2) / gaussianPriorOnExponentialFibre s

/-- The genuine supremum defining the one-chart source distortion, rather
than a constant inserted into the complexity field by convention. -/
def exponentialExactChartDistortionSup (s : ℝ) : ℝ :=
  sSup (Set.range (fun h : ℝ => exponentialAmbientPriorRatio s h))

theorem exponentialAmbientPriorRatio_le_one (s h : ℝ) :
    exponentialAmbientPriorRatio s h ≤ 1 := by
  exact exponentialAmbientPrior_ratio_le_one s h

theorem exponentialAmbientPriorRatio_at_zero (s : ℝ) :
    exponentialAmbientPriorRatio s 0 = 1 := by
  exact exponentialAmbientPrior_ratio_at_zero s

theorem exponentialExactChartDistortionSup_eq_one (s : ℝ) :
    exponentialExactChartDistortionSup s = 1 := by
  unfold exponentialExactChartDistortionSup
  apply le_antisymm
  · apply csSup_le
    · exact ⟨exponentialAmbientPriorRatio s 0, ⟨0, rfl⟩⟩
    · intro b hb
      rcases hb with ⟨h, rfl⟩
      exact exponentialAmbientPriorRatio_le_one s h
  · apply le_csSup
    · refine ⟨1, ?_⟩
      intro b hb
      rcases hb with ⟨h, rfl⟩
      exact exponentialAmbientPriorRatio_le_one s h
    · rw [← exponentialAmbientPriorRatio_at_zero s]
      exact ⟨0, rfl⟩

theorem exponentialExactChartDistortion_eq_sup (s : ℝ) :
    exponentialExactChartDistortion s = exponentialExactChartDistortionSup s := by
  rw [exponentialExactChartDistortion_one, exponentialExactChartDistortionSup_eq_one]

/-- The displayed P1 `G_q` integrand for this actual one-chart nonlinear
geometry: normal Gram `J=exp(-s)`, zero remainder, exact effective radius,
identity-chart distortion, and overlap one. -/
def exponentialExactGqField (q : ℕ) (s : ℝ) : ℝ :=
  (gaussianPriorOnExponentialFibre s / exponentialNormalJacobian s) *
    exponentialExactOverlap s * exponentialExactChartDistortion s *
      (1 + (exponentialExactEffectiveRadius s)⁻¹ ^ q +
        ((exponentialExactRemainder s + 1) / exponentialNormalJacobian s) ^ q +
        ((exponentialExactRemainder s + 1) / (exponentialNormalJacobian s) ^ 2) ^ q)

private theorem inverse_exponentialNormalJacobian (s : ℝ) :
    (exponentialNormalJacobian s)⁻¹ = Real.exp s := by
  unfold exponentialNormalJacobian
  rw [Real.exp_neg]
  exact inv_inv _

private theorem inverse_exponentialExactEffectiveRadius (s : ℝ) :
    (exponentialExactEffectiveRadius s)⁻¹ = 2 * Real.exp s := by
  unfold exponentialExactEffectiveRadius
  rw [inv_div, div_eq_mul_inv, inverse_exponentialNormalJacobian]

/-- Exact decomposition of the nonlinear one-chart `G_q` field into four
shifted Gaussian densities: base mass, effective radius, physical normal
scale, and rescaled Taylor transport. -/
theorem exponentialExactGqField_eq_linearGaussians (q : ℕ) (s : ℝ) :
    exponentialExactGqField q s =
      exponentialLinearGaussian 1 s +
        (2 : ℝ) ^ q * exponentialLinearGaussian (q + 1) s +
        exponentialLinearGaussian (q + 1) s +
        exponentialLinearGaussian (2 * q + 1) s := by
  unfold exponentialExactGqField exponentialExactOverlap exponentialExactChartDistortion
    exponentialExactRemainder
  rw [← exponentialFibreComplexity_eq_prior_div_normalJacobian]
  simp only [zero_add]
  have hradius : (exponentialExactEffectiveRadius s)⁻¹ ^ q =
      (2 * Real.exp s) ^ q := by
    exact congrArg (fun x : ℝ => x ^ q) (inverse_exponentialExactEffectiveRadius s)
  have hnormal : ((1 : ℝ) / exponentialNormalJacobian s) ^ q = (Real.exp s) ^ q := by
    rw [one_div, inverse_exponentialNormalJacobian]
  have hnormal_sq : ((1 : ℝ) / (exponentialNormalJacobian s) ^ 2) ^ q =
      (Real.exp s ^ 2) ^ q := by
    rw [one_div, ← inv_pow, inverse_exponentialNormalJacobian]
  rw [hradius, hnormal, hnormal_sq]
  have hq : Real.exp s ^ q = Real.exp ((q : ℝ) * s) := by
    simpa using (Real.exp_nat_mul s q).symm
  have htwoq : (Real.exp s ^ 2) ^ q = Real.exp ((2 * q : ℝ) * s) := by
    calc
      (Real.exp s ^ 2) ^ q = Real.exp s ^ (2 * q) := (pow_mul _ 2 q).symm
      _ = Real.exp ((2 * q : ℕ) * s) := (Real.exp_nat_mul s (2 * q)).symm
      _ = Real.exp ((2 * q : ℝ) * s) := by
        push_cast
        ring
  unfold exponentialLinearGaussian
  rw [mul_pow, hq, htwoq]
  repeat' rw [← Real.exp_add]
  unfold exponentialFibreComplexity
  have hbase : Real.exp s * Real.exp (-(s ^ 2) / 2) =
      Real.exp (1 * s + -(s ^ 2) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hqbase : Real.exp s * Real.exp (-(s ^ 2) / 2) * Real.exp ((q : ℝ) * s) =
      Real.exp ((q + 1 : ℝ) * s + -(s ^ 2) / 2) := by
    calc
      Real.exp s * Real.exp (-(s ^ 2) / 2) * Real.exp ((q : ℝ) * s) =
          Real.exp (s + -(s ^ 2) / 2) * Real.exp ((q : ℝ) * s) := by
            rw [← Real.exp_add]
      _ = Real.exp ((s + -(s ^ 2) / 2) + (q : ℝ) * s) := by rw [← Real.exp_add]
      _ = Real.exp ((q + 1 : ℝ) * s + -(s ^ 2) / 2) := by
        congr 1
        ring
  have htwoqbase : Real.exp s * Real.exp (-(s ^ 2) / 2) * Real.exp ((2 * q : ℝ) * s) =
      Real.exp ((2 * q + 1 : ℝ) * s + -(s ^ 2) / 2) := by
    calc
      Real.exp s * Real.exp (-(s ^ 2) / 2) * Real.exp ((2 * q : ℝ) * s) =
          Real.exp (s + -(s ^ 2) / 2) * Real.exp ((2 * q : ℝ) * s) := by
            rw [← Real.exp_add]
      _ = Real.exp ((s + -(s ^ 2) / 2) + (2 * q : ℝ) * s) := by rw [← Real.exp_add]
      _ = Real.exp ((2 * q + 1 : ℝ) * s + -(s ^ 2) / 2) := by
        congr 1
        ring
  calc
    Real.exp s * Real.exp (-(s ^ 2) / 2) * 1 * 1 *
        (1 + 2 ^ q * Real.exp ((q : ℝ) * s) + Real.exp ((q : ℝ) * s) +
          Real.exp ((2 * q : ℝ) * s)) =
      Real.exp s * Real.exp (-(s ^ 2) / 2) +
        2 ^ q * (Real.exp s * Real.exp (-(s ^ 2) / 2) * Real.exp ((q : ℝ) * s)) +
        Real.exp s * Real.exp (-(s ^ 2) / 2) * Real.exp ((q : ℝ) * s) +
        Real.exp s * Real.exp (-(s ^ 2) / 2) * Real.exp ((2 * q : ℝ) * s) := by ring
    _ = Real.exp (1 * s + -s ^ 2 / 2) +
        2 ^ q * Real.exp ((q + 1) * s + -s ^ 2 / 2) +
        Real.exp ((q + 1) * s + -s ^ 2 / 2) +
        Real.exp ((2 * q + 1) * s + -s ^ 2 / 2) := by
      rw [hqbase, htwoqbase, hbase]

/-- The P1 complexity integral is finite for every natural `q`, derived from
the actual nonconstant normal scale and Gaussian source. No branchwise
summability premise is introduced. -/
theorem integrable_exponentialExactGqField (q : ℕ) :
    Integrable (exponentialExactGqField q) volume := by
  rw [show exponentialExactGqField q = fun s =>
      exponentialLinearGaussian 1 s +
        (2 : ℝ) ^ q * exponentialLinearGaussian (q + 1) s +
        exponentialLinearGaussian (q + 1) s +
        exponentialLinearGaussian (2 * q + 1) s by
      funext s
      exact exponentialExactGqField_eq_linearGaussians q s]
  refine (((integrable_exponentialLinearGaussian 1).add
      ((integrable_exponentialLinearGaussian (q + 1)).const_mul ((2 : ℝ) ^ q))).add
      (integrable_exponentialLinearGaussian (q + 1))).add ?_
  exact integrable_exponentialLinearGaussian (2 * q + 1)

/-- `q=8` is one explicit admissible complexity exponent in this `d=2,m=1`
example, while its full displayed geometric field remains integrable. -/
theorem exponentialExactGqExponent_admissible : 2 + 1 + 4 < 8 := by norm_num

theorem integrable_exponentialExactGqField_eight :
    Integrable (exponentialExactGqField 8) volume :=
  integrable_exponentialExactGqField 8

/-- The true ambient Gaussian prior times the true Gaussian observation
likelihood for the nonlinear forward map. Both factors are retained. -/
def exponentialAmbientLikelihood (epsilon : ℝ) (x : ℝ × ℝ) : ℝ :=
  Real.exp (-(x.1 ^ 2 + x.2 ^ 2) / 2) *
    Real.exp (-(exponentialForward x ^ 2) / (2 * epsilon ^ 2))

/-- The normal likelihood in the exact residual coordinate. -/
def exponentialNormalLikelihood (epsilon v : ℝ) : ℝ :=
  Real.exp (-(v ^ 2) / (2 * epsilon ^ 2))

theorem integrable_exponentialNormalLikelihood {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Integrable (exponentialNormalLikelihood epsilon) volume := by
  have hcoefficient : 0 < 1 / (2 * epsilon ^ 2) := by positivity
  convert integrable_exp_neg_mul_sq hcoefficient using 1
  funext v
  unfold exponentialNormalLikelihood
  congr 1
  ring

/-- Exact normal mass in the variable-Jacobian chart.  The normal coordinate
is the *true* residual coordinate, so this is the factor which cancels the
Gaussian observation normalization in a clean-fibre limit. -/
theorem integral_exponentialNormalLikelihood {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∫ v : ℝ, exponentialNormalLikelihood epsilon v ∂volume =
      Real.sqrt (2 * Real.pi) * epsilon := by
  calc
    ∫ v : ℝ, exponentialNormalLikelihood epsilon v ∂volume =
        ∫ v : ℝ, Real.exp (-(1 / (2 * epsilon ^ 2)) * v ^ 2) ∂volume := by
      congr 1
      funext v
      unfold exponentialNormalLikelihood
      congr 1
      field_simp [ne_of_gt hepsilon]
    _ = Real.sqrt (Real.pi / (1 / (2 * epsilon ^ 2))) :=
      integral_gaussian (1 / (2 * epsilon ^ 2))
    _ = Real.sqrt (2 * Real.pi) * epsilon := by
      have hmass := VPSP.P1GaussianNormalProfile.gaussianMass_halfLinearScale
        (a := 2) (epsilon := epsilon) (by norm_num) hepsilon
      convert hmass using 1 <;> ring_nf

/-- The complete actual likelihood after charting, including the variable
Jacobian factor dictated by change of variables. -/
def exponentialCoordinateLikelihood (epsilon : ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.exp z.1 *
    Real.exp (-(z.1 ^ 2 + (Real.exp z.1 * z.2) ^ 2) / 2) *
      exponentialNormalLikelihood epsilon z.2

theorem exponentialCoordinateLikelihood_eq_chartedAmbient (epsilon : ℝ) (z : ℝ × ℝ) :
    exponentialCoordinateLikelihood epsilon z =
      (exponentialTubeCoordinateDerivative z).det *
        exponentialAmbientLikelihood epsilon (exponentialTubeCoordinate z) := by
  unfold exponentialCoordinateLikelihood exponentialAmbientLikelihood exponentialNormalLikelihood
  rw [exponentialTubeCoordinateDerivative_det, exponentialForward_tubeCoordinate]
  simp only [exponentialTubeCoordinate]
  rw [mul_assoc]

theorem exponentialCoordinateLikelihood_nonneg (epsilon : ℝ) (z : ℝ × ℝ) :
    0 ≤ exponentialCoordinateLikelihood epsilon z := by
  unfold exponentialCoordinateLikelihood exponentialNormalLikelihood
  positivity

/-- The charted actual likelihood is bounded by the true noncompact
`pi / J_normal` fibre weight times the exact normal Gaussian.  No surrogate
linear forward map is used in this estimate. -/
theorem exponentialCoordinateLikelihood_le_fibre_normal
    (epsilon : ℝ) (z : ℝ × ℝ) :
    exponentialCoordinateLikelihood epsilon z ≤
      exponentialFibreComplexity z.1 * exponentialNormalLikelihood epsilon z.2 := by
  unfold exponentialCoordinateLikelihood exponentialFibreComplexity
  have hsplit :
      Real.exp (-(z.1 ^ 2 + (Real.exp z.1 * z.2) ^ 2) / 2) =
        Real.exp (-(z.1 ^ 2) / 2) *
          Real.exp (-((Real.exp z.1 * z.2) ^ 2) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit]
  have hnormal_nonneg : 0 ≤ exponentialNormalLikelihood epsilon z.2 := by
    unfold exponentialNormalLikelihood
    exact Real.exp_nonneg _
  have hprefix_nonneg : 0 ≤ Real.exp z.1 * Real.exp (-(z.1 ^ 2) / 2) := by
    positivity
  have hmiddle : Real.exp (-((Real.exp z.1 * z.2) ^ 2) / 2) ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have hsquare : 0 ≤ (Real.exp z.1 * z.2) ^ 2 := sq_nonneg _
    linarith
  calc
    Real.exp z.1 *
        (Real.exp (-(z.1 ^ 2) / 2) *
          Real.exp (-((Real.exp z.1 * z.2) ^ 2) / 2)) *
        exponentialNormalLikelihood epsilon z.2 =
      (Real.exp z.1 * Real.exp (-(z.1 ^ 2) / 2) *
        exponentialNormalLikelihood epsilon z.2) *
          Real.exp (-((Real.exp z.1 * z.2) ^ 2) / 2) := by ring
    _ ≤ (Real.exp z.1 * Real.exp (-(z.1 ^ 2) / 2) *
        exponentialNormalLikelihood epsilon z.2) * 1 :=
      mul_le_mul_of_nonneg_left hmiddle
        (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) hnormal_nonneg)
    _ = Real.exp z.1 * Real.exp (-(z.1 ^ 2) / 2) *
        exponentialNormalLikelihood epsilon z.2 := by ring

private theorem continuous_exponentialCoordinateLikelihood (epsilon : ℝ) :
    Continuous (exponentialCoordinateLikelihood epsilon) := by
  unfold exponentialCoordinateLikelihood exponentialNormalLikelihood
  fun_prop

/-- The nonconstant `pi / J` fibre coefficient and the normal Gaussian give
an actual integrable two-variable majorant for the charted nonlinear
likelihood. -/
theorem integrable_exponentialCoordinateLikelihood {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Integrable (exponentialCoordinateLikelihood epsilon) volume := by
  have hmajorant : Integrable (fun z : ℝ × ℝ =>
      exponentialFibreComplexity z.1 * exponentialNormalLikelihood epsilon z.2) volume := by
    rw [Measure.volume_eq_prod]
    exact integrable_exponentialFibreComplexity.mul_prod
      (integrable_exponentialNormalLikelihood hepsilon)
  refine hmajorant.mono' (continuous_exponentialCoordinateLikelihood epsilon).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (exponentialCoordinateLikelihood_nonneg epsilon z)]
  exact exponentialCoordinateLikelihood_le_fibre_normal epsilon z

/-- Integrability of the actual ambient likelihood follows through the exact
variable-Jacobian change-of-variables theorem, not from a coordinate-only
calculation. -/
theorem integrable_exponentialAmbientLikelihood {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Integrable (exponentialAmbientLikelihood epsilon) volume := by
  have htransport :=
    VPSP.P1TwoVariableTubeJacobian.integrable_iff_integrable_abs_det_fderiv_mul
      exponentialTubeCoordinate exponentialTubeCoordinateDerivative
      hasFDerivAt_exponentialTubeCoordinate exponentialTubeCoordinate_bijective
      (exponentialAmbientLikelihood epsilon)
  have hcoordinate : Integrable (fun z : ℝ × ℝ =>
      |(exponentialTubeCoordinateDerivative z).det| *
        exponentialAmbientLikelihood epsilon (exponentialTubeCoordinate z)) volume := by
    have hfun : (fun z : ℝ × ℝ =>
        |(exponentialTubeCoordinateDerivative z).det| *
          exponentialAmbientLikelihood epsilon (exponentialTubeCoordinate z)) =
        exponentialCoordinateLikelihood epsilon := by
      funext z
      rw [abs_of_pos (exponentialTubeCoordinateDerivative_det_pos z)]
      exact (exponentialCoordinateLikelihood_eq_chartedAmbient epsilon z).symm
    rw [hfun]
    exact integrable_exponentialCoordinateLikelihood hepsilon
  exact htransport.mpr hcoordinate

/-- The entire ambient nonlinear likelihood is controlled by the literal
nonconstant clean-fibre coefficient times the exact normal mass.  This is a
real change-of-variables calculation: the `exp s` chart Jacobian is retained,
then identified with `1 / J_normal`; it is not an assumed `pi/J` envelope. -/
theorem integral_exponentialAmbientLikelihood_le_fibre_complexity
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∫ x : ℝ × ℝ, exponentialAmbientLikelihood epsilon x ∂volume ≤
      (∫ s : ℝ, exponentialFibreComplexity s ∂volume) *
        (Real.sqrt (2 * Real.pi) * epsilon) := by
  have hcoordinate := integrable_exponentialCoordinateLikelihood hepsilon
  have hmajorant : Integrable (fun z : ℝ × ℝ =>
      exponentialFibreComplexity z.1 * exponentialNormalLikelihood epsilon z.2) volume := by
    rw [Measure.volume_eq_prod]
    exact integrable_exponentialFibreComplexity.mul_prod
      (integrable_exponentialNormalLikelihood hepsilon)
  calc
    ∫ x : ℝ × ℝ, exponentialAmbientLikelihood epsilon x ∂volume =
        ∫ z : ℝ × ℝ, exponentialCoordinateLikelihood epsilon z ∂volume := by
      calc
        ∫ x : ℝ × ℝ, exponentialAmbientLikelihood epsilon x ∂volume =
            ∫ z : ℝ × ℝ,
              |(exponentialTubeCoordinateDerivative z).det| *
                exponentialAmbientLikelihood epsilon (exponentialTubeCoordinate z) ∂volume :=
          VPSP.P1TwoVariableTubeJacobian.integral_eq_integral_abs_det_fderiv_mul
            exponentialTubeCoordinate exponentialTubeCoordinateDerivative
            hasFDerivAt_exponentialTubeCoordinate exponentialTubeCoordinate_bijective
            (exponentialAmbientLikelihood epsilon)
        _ = ∫ z : ℝ × ℝ, exponentialCoordinateLikelihood epsilon z ∂volume := by
          congr 1
          funext z
          rw [abs_of_pos (exponentialTubeCoordinateDerivative_det_pos z)]
          exact (exponentialCoordinateLikelihood_eq_chartedAmbient epsilon z).symm
    _ ≤ ∫ z : ℝ × ℝ,
        exponentialFibreComplexity z.1 * exponentialNormalLikelihood epsilon z.2 ∂volume :=
      integral_mono hcoordinate hmajorant (exponentialCoordinateLikelihood_le_fibre_normal epsilon)
    _ = (∫ s : ℝ, exponentialFibreComplexity s ∂volume) *
        (∫ v : ℝ, exponentialNormalLikelihood epsilon v ∂volume) := by
      rw [Measure.volume_eq_prod, integral_prod_mul]
    _ = (∫ s : ℝ, exponentialFibreComplexity s ∂volume) *
        (Real.sqrt (2 * Real.pi) * epsilon) := by
      rw [integral_exponentialNormalLikelihood hepsilon]

/-- The generic local tube theorem applies to the nonlinear variable-J chart
without any linearized surrogate: on every fixed normal window, the literal
ambient likelihood is bounded by the actual `pi/J` fibre coefficient times
the explicit normal factor.  This also exercises the local (not only global)
change-of-variables hypotheses used by a countable atlas. -/
theorem integralOn_exponentialTubeImage_le_fibre_complexity
    {epsilon rho : ℝ} (hepsilon : 0 < epsilon) :
    ∫ x in exponentialTubeCoordinate '' (univ ×ˢ Icc (-rho) rho),
      exponentialAmbientLikelihood epsilon x ∂volume ≤
      (∫ s : ℝ, exponentialFibreComplexity s ∂volume) *
        (2 * Real.sqrt (2 * Real.pi) * epsilon) := by
  let tube : Set (ℝ × ℝ) := univ ×ˢ Icc (-rho) rho
  have hcoordinate_eq : (fun z : ℝ × ℝ =>
      |(exponentialTubeCoordinateDerivative z).det| *
        exponentialAmbientLikelihood epsilon (exponentialTubeCoordinate z)) =
      exponentialCoordinateLikelihood epsilon := by
    funext z
    rw [abs_of_pos (exponentialTubeCoordinateDerivative_det_pos z)]
    exact (exponentialCoordinateLikelihood_eq_chartedAmbient epsilon z).symm
  have hcoordinate_integrable : IntegrableOn (fun z : ℝ × ℝ =>
      |(exponentialTubeCoordinateDerivative z).det| *
        exponentialAmbientLikelihood epsilon (exponentialTubeCoordinate z)) tube volume := by
    rw [hcoordinate_eq]
    exact (integrable_exponentialCoordinateLikelihood hepsilon).integrableOn
  have hcoordinate_bound : ∀ s h, h ∈ Icc (-rho) rho →
      |(exponentialTubeCoordinateDerivative (s, h)).det| *
          exponentialAmbientLikelihood epsilon (exponentialTubeCoordinate (s, h)) ≤
        exponentialFibreComplexity s *
          Real.exp (-(‖(h : ℝ)‖ ^ 2) / (2 * epsilon ^ 2)) := by
    intro s h _
    rw [abs_of_pos (exponentialTubeCoordinateDerivative_det_pos (s, h))]
    rw [← exponentialCoordinateLikelihood_eq_chartedAmbient]
    simpa [exponentialNormalLikelihood, Real.norm_eq_abs, sq_abs] using
      (exponentialCoordinateLikelihood_le_fibre_normal epsilon (s, h))
  have hnormal_lower : ∀ (_s : ℝ) (h : ℝ), |h| ≤ rho →
      ((1 : ℝ) / 2) * |h| ≤ ‖(h : ℝ)‖ := by
    intro _ h _
    rw [Real.norm_eq_abs]
    have habs : 0 ≤ |h| := abs_nonneg _
    nlinarith
  simpa [tube] using
    (VPSP.P1TwoVariableTubeNormalEnvelope.integralOn_chartImage_le_of_actual_normalLower
      exponentialTubeCoordinate exponentialTubeCoordinateDerivative
      (exponentialAmbientLikelihood epsilon) exponentialFibreComplexity
      (fun _ h : ℝ => (h : ℝ)) (1 : ℝ) epsilon rho
      (by
        intro z hz
        exact (hasFDerivAt_exponentialTubeCoordinate z).hasFDerivWithinAt)
      (by exact exponentialTubeCoordinate_bijective.injective.injOn)
      integrable_exponentialFibreComplexity
      (by intro s; unfold exponentialFibreComplexity; positivity)
      (by norm_num) hepsilon
      (by simpa [tube] using hcoordinate_integrable)
      hcoordinate_bound hnormal_lower)

theorem exponentialForward_eq_zero_iff (x : ℝ × ℝ) :
    exponentialForward x = 0 ↔ ∃ s : ℝ, x = exponentialTubeCoordinate (s, 0) := by
  constructor
  · intro hx
    refine ⟨x.1, ?_⟩
    apply Prod.ext
    · rfl
    · unfold exponentialForward at hx
      have hsecond : x.2 = 0 := by
        exact (mul_eq_zero.mp hx).resolve_left (ne_of_gt (Real.exp_pos _))
      simp [exponentialTubeCoordinate, hsecond]
  · rintro ⟨s, rfl⟩
    simp [exponentialForward, exponentialTubeCoordinate]

/-- The nonlinear forward map has an exact normal residual in its own tube
coordinates, despite the nonconstant normal scale in ambient coordinates. -/
theorem exponentialTube_exact_normal_residual (s v : ℝ) :
    exponentialForward (exponentialTubeCoordinate (s, v)) -
      exponentialForward (exponentialTubeCoordinate (s, 0)) = v := by
  simp [exponentialForward_tubeCoordinate]

/-- Local change of variables with the genuine nonconstant factor. -/
theorem integralOn_exponentialTubeImage_eq
    (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) (g : ℝ × ℝ → ℝ) :
    ∫ x in exponentialTubeCoordinate '' s, g x =
      ∫ z in s, Real.exp z.1 * g (exponentialTubeCoordinate z) := by
  simpa only [exponentialTubeCoordinateDerivative_det,
    abs_of_pos (Real.exp_pos _)] using
    (VPSP.P1TwoVariableTubeJacobian.integralOn_image_eq_integralOn_abs_det_fderiv_mul
      exponentialTubeCoordinate exponentialTubeCoordinateDerivative s hs
      (fun z _ => (hasFDerivAt_exponentialTubeCoordinate z).hasFDerivWithinAt)
      exponentialTubeCoordinate_bijective.injective.injOn g)

/-- The exact same nonconstant factor is present in the local integrability
criterion, so it cannot be dropped when assembling a Gaussian tube envelope. -/
theorem integrableOn_exponentialTubeImage_iff
    (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) (g : ℝ × ℝ → ℝ) :
    IntegrableOn g (exponentialTubeCoordinate '' s) volume ↔
      IntegrableOn (fun z => Real.exp z.1 * g (exponentialTubeCoordinate z)) s volume := by
  simpa only [exponentialTubeCoordinateDerivative_det,
    abs_of_pos (Real.exp_pos _)] using
    (VPSP.P1TwoVariableTubeJacobian.integrableOn_image_iff_integrableOn_abs_det_fderiv_mul
      exponentialTubeCoordinate exponentialTubeCoordinateDerivative s hs
      (fun z _ => (hasFDerivAt_exponentialTubeCoordinate z).hasFDerivWithinAt)
      exponentialTubeCoordinate_bijective.injective.injOn g)

end

end VPSP.P1VariableJacobianTubeChart

#print axioms VPSP.P1VariableJacobianTubeChart.hasFDerivAt_exponentialTubeCoordinate
#print axioms VPSP.P1VariableJacobianTubeChart.exponentialTubeCoordinateDerivative_det
#print axioms VPSP.P1VariableJacobianTubeChart.reciprocal_normalScale_eq_chartJacobian
#print axioms VPSP.P1VariableJacobianTubeChart.exponentialFibreComplexity_eq_prior_div_normalJacobian
#print axioms VPSP.P1VariableJacobianTubeChart.integrable_exponentialFibreComplexity
#print axioms VPSP.P1VariableJacobianTubeChart.integrable_exponentialLinearGaussian
#print axioms VPSP.P1VariableJacobianTubeChart.exponentialExactChartDistortionSup_eq_one
#print axioms VPSP.P1VariableJacobianTubeChart.exponentialExactGqField_eq_linearGaussians
#print axioms VPSP.P1VariableJacobianTubeChart.integrable_exponentialExactGqField
#print axioms VPSP.P1VariableJacobianTubeChart.integrable_exponentialExactGqField_eight
#print axioms VPSP.P1VariableJacobianTubeChart.integral_exponentialNormalLikelihood
#print axioms VPSP.P1VariableJacobianTubeChart.integrable_exponentialCoordinateLikelihood
#print axioms VPSP.P1VariableJacobianTubeChart.integrable_exponentialAmbientLikelihood
#print axioms VPSP.P1VariableJacobianTubeChart.integral_exponentialAmbientLikelihood_le_fibre_complexity
#print axioms VPSP.P1VariableJacobianTubeChart.integralOn_exponentialTubeImage_le_fibre_complexity
#print axioms VPSP.P1VariableJacobianTubeChart.integralOn_exponentialTubeImage_eq
#print axioms VPSP.P1VariableJacobianTubeChart.integrableOn_exponentialTubeImage_iff
