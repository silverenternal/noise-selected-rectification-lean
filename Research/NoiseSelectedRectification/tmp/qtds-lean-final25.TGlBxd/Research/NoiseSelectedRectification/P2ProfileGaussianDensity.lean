import Research.NoiseSelectedRectification.P2ProfileIsolatedRescaling
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Actual Gaussian density and root-uniform majorant ingredients

The Phase-II profile route works with one genuine ambient density.  This
module records its exact factorization and the two analytic inequalities used
for the isolated-branch assembly: a shifted-prior bound that exposes the
Gaussian root weight, and the rescaled likelihood coercivity derived from the
literal residual energy.  Neither result assigns a synthetic density to a
branch.
-/

namespace VPSP.P2ProfileGaussianDensity

open MeasureTheory
open VPSP.P1UniformlySeparatedCleanFibreClass
open VPSP.P1UniformlySeparatedCleanFibreClass.UniformlySeparatedSimpleRootProfile
open VPSP.P2ProfileIsolatedRescaling

noncomputable section

/-- The unnormalised standard Gaussian prior on the ambient plane. -/
def gaussianPrior (z : ℝ × ℝ) : ℝ :=
  Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / 2)

/-- The actual finite-noise likelihood of the residual profile. -/
def profileLikelihood (profile : UniformlySeparatedSimpleRootProfile)
    (epsilon : ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.exp (-(profile.energy z / (2 * epsilon ^ 2)))

/-- The single genuine ambient integrand used for every later tube and
complement integral. -/
def profileDensity (profile : UniformlySeparatedSimpleRootProfile)
    (epsilon : ℝ) (z : ℝ × ℝ) : ℝ :=
  gaussianPrior z * profileLikelihood profile epsilon z

/-- The root-uniform coordinate majorant used for isolated branch mass. Its
first factor is the physical root weight; the remaining product is a common
integrable Gaussian once the profile geometry has supplied positive `c` and
`1-rho`. -/
def isolatedDensityMajorant (c rho r : ℝ) (q : ℝ × ℝ) : ℝ :=
  Real.exp (-r ^ 2 / 4) *
    Real.exp (-((1 - rho) ^ 2 * c ^ 2 * q.1 ^ 2 / 4)) *
    Real.exp (-((1 - rho) ^ 2 * q.2 ^ 2 / 4))

theorem gaussianPrior_nonneg (z : ℝ × ℝ) : 0 ≤ gaussianPrior z := Real.exp_nonneg _

theorem profileLikelihood_nonneg (profile : UniformlySeparatedSimpleRootProfile)
    (epsilon : ℝ) (z : ℝ × ℝ) : 0 ≤ profileLikelihood profile epsilon z := Real.exp_nonneg _

theorem profileDensity_nonneg (profile : UniformlySeparatedSimpleRootProfile)
    (epsilon : ℝ) (z : ℝ × ℝ) : 0 ≤ profileDensity profile epsilon z :=
  mul_nonneg (gaussianPrior_nonneg z) (profileLikelihood_nonneg profile epsilon z)

theorem continuous_gaussianPrior : Continuous gaussianPrior := by
  unfold gaussianPrior
  fun_prop

theorem continuous_profileLikelihood (profile : UniformlySeparatedSimpleRootProfile)
    (epsilon : ℝ) : Continuous (profileLikelihood profile epsilon) := by
  have hg : Continuous profile.g := profile.contDiff_three.continuous
  unfold profileLikelihood UniformlySeparatedSimpleRootProfile.energy
    UniformlySeparatedSimpleRootProfile.forward
  fun_prop

/-- The actual density is continuous before it is restricted to any physical
tube. This is the analytic input later needed to apply local change of
variables and set-integral comparison on compact coordinate boxes. -/
theorem continuous_profileDensity (profile : UniformlySeparatedSimpleRootProfile)
    (epsilon : ℝ) : Continuous (profileDensity profile epsilon) := by
  exact continuous_gaussianPrior.mul (continuous_profileLikelihood profile epsilon)

theorem profile_energy_nonneg (profile : UniformlySeparatedSimpleRootProfile) (z : ℝ × ℝ) :
    0 ≤ profile.energy z := by
  unfold UniformlySeparatedSimpleRootProfile.energy
  positivity

theorem profileLikelihood_le_one (profile : UniformlySeparatedSimpleRootProfile)
    (epsilon : ℝ) (z : ℝ × ℝ) : profileLikelihood profile epsilon z ≤ 1 := by
  unfold profileLikelihood
  rw [Real.exp_le_one_iff]
  exact neg_nonpos.mpr <| div_nonneg (profile_energy_nonneg profile z) (by positivity)

theorem profileDensity_le_gaussianPrior (profile : UniformlySeparatedSimpleRootProfile)
    (epsilon : ℝ) (z : ℝ × ℝ) : profileDensity profile epsilon z ≤ gaussianPrior z := by
  unfold profileDensity
  exact mul_le_of_le_one_right (gaussianPrior_nonneg z) (profileLikelihood_le_one profile epsilon z)

theorem integrable_gaussianPrior : Integrable gaussianPrior volume := by
  have hfactor : Integrable (fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hproduct : Integrable (fun z : ℝ × ℝ =>
      Real.exp (-(1 / 2 : ℝ) * z.1 ^ 2) *
        Real.exp (-(1 / 2 : ℝ) * z.2 ^ 2)) volume := by
    rw [Measure.volume_eq_prod]
    exact hfactor.mul_prod hfactor
  refine hproduct.congr ?_
  filter_upwards with z
  unfold gaussianPrior
  rw [← Real.exp_add]
  congr 1
  ring

/-- The real finite-noise density is globally integrable by domination by the
ambient prior, before any physical tube is selected. -/
theorem integrable_profileDensity (profile : UniformlySeparatedSimpleRootProfile)
    (epsilon : ℝ) : Integrable (profileDensity profile epsilon) volume := by
  refine integrable_gaussianPrior.mono'
    (continuous_profileDensity profile epsilon).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (profileDensity_nonneg profile epsilon z)]
  exact profileDensity_le_gaussianPrior profile epsilon z

/-- The shifted Gaussian prior exposes exactly the `exp(-r^2/4)` root weight.
The remaining `exp(epsilon^2 u^2/2)` factor is deliberately retained, since
the likelihood must absorb it through a genuine small-noise argument. -/
theorem gaussianPrior_isolatedRescaling_le
    (r epsilon u v : ℝ) :
    gaussianPrior (isolatedRescaling r epsilon u v) ≤
      Real.exp (-r ^ 2 / 4) * Real.exp (epsilon ^ 2 * u ^ 2 / 2) := by
  unfold gaussianPrior isolatedRescaling isolatedTubeCoordinate
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hx : 0 ≤ (r + 2 * (epsilon * u)) ^ 2 := sq_nonneg _
  have hy : 0 ≤ (1 + epsilon * v) ^ 2 := sq_nonneg _
  nlinarith

/-- A scalar exponent lower bound reverses to the correct likelihood upper
bound. Keeping this lemma separate prevents sign mistakes when local normal
estimates are attached to the real density. -/
theorem profileLikelihood_le_of_exponent_lower
    {profile : UniformlySeparatedSimpleRootProfile} {epsilon : ℝ} {z : ℝ × ℝ}
    {lower : ℝ} (hlower : lower ≤ profile.energy z / (2 * epsilon ^ 2)) :
    profileLikelihood profile epsilon z ≤ Real.exp (-lower) := by
  unfold profileLikelihood
  exact Real.exp_le_exp.mpr (neg_le_neg hlower)

/-- The profile F-side coercivity gives a root-uniform upper bound for the
*actual* finite-noise likelihood in rescaled isolated coordinates. -/
theorem exists_isolated_profileLikelihood_bound
    (profile : UniformlySeparatedSimpleRootProfile) :
    ∃ c rho : ℝ, 0 < c ∧ 0 < rho ∧ rho ≤ 1 / 4 ∧
      ∀ ⦃r : ℝ⦄, r ∈ profile.roots → ∀ {epsilon u v : ℝ},
        0 < epsilon → |epsilon * u| ≤ rho → |epsilon * v| ≤ rho →
          profileLikelihood profile epsilon (isolatedRescaling r epsilon u v) ≤
            Real.exp (-((1 - rho) ^ 2 * (c ^ 2 * u ^ 2 + v ^ 2) / 2)) := by
  rcases exists_rescaled_isolated_exponent_lower_bound profile with
    ⟨c, rho, hc, hrho, hrho_quarter, hcoercive⟩
  refine ⟨c, rho, hc, hrho, hrho_quarter, ?_⟩
  intro r hr epsilon u v hepsilon hu hv
  exact profileLikelihood_le_of_exponent_lower
    (hcoercive hr hepsilon hu hv)

/-- A common small-noise threshold lets the actual likelihood absorb the
shifted-prior cost.  The resulting product-Gaussian majorant is uniform in
the literal root, with the only root dependence carried by the already
summable factor `exp(-r^2/4)`. -/
theorem exists_isolated_profileDensity_majorant
    (profile : UniformlySeparatedSimpleRootProfile) :
    ∃ c rho epsilon₀ : ℝ, 0 < c ∧ 0 < rho ∧ rho ≤ 1 / 4 ∧ 0 < epsilon₀ ∧
      ∀ ⦃r : ℝ⦄, r ∈ profile.roots → ∀ {epsilon u v : ℝ},
        0 < epsilon → epsilon ≤ epsilon₀ →
        |epsilon * u| ≤ rho → |epsilon * v| ≤ rho →
          profileDensity profile epsilon (isolatedRescaling r epsilon u v) ≤
            Real.exp (-r ^ 2 / 4) *
              Real.exp (-((1 - rho) ^ 2 * c ^ 2 * u ^ 2 / 4)) *
              Real.exp (-((1 - rho) ^ 2 * v ^ 2 / 4)) := by
  rcases exists_isolated_profileLikelihood_bound profile with
    ⟨c, rho, hc, hrho, hrho_quarter, hlikelihood⟩
  let epsilon₀ : ℝ := (1 - rho) * c / 2
  have hone_rho : 0 < 1 - rho := by linarith
  have hepsilon₀ : 0 < epsilon₀ := by
    dsimp [epsilon₀]
    positivity
  refine ⟨c, rho, epsilon₀, hc, hrho, hrho_quarter, hepsilon₀, ?_⟩
  intro r hr epsilon u v hepsilon heps hu hv
  have hprior := gaussianPrior_isolatedRescaling_le r epsilon u v
  have hlike := hlikelihood hr hepsilon hu hv
  have hproduct :
      profileDensity profile epsilon (isolatedRescaling r epsilon u v) ≤
        (Real.exp (-r ^ 2 / 4) * Real.exp (epsilon ^ 2 * u ^ 2 / 2)) *
          Real.exp (-((1 - rho) ^ 2 * (c ^ 2 * u ^ 2 + v ^ 2) / 2)) := by
    unfold profileDensity
    exact mul_le_mul hprior hlike (Real.exp_nonneg _) (by positivity)
  have heps_nonneg : 0 ≤ epsilon := hepsilon.le
  have hthreshold_nonneg : 0 ≤ (1 - rho) * c / 2 := hepsilon₀.le
  have heps_sq : epsilon ^ 2 ≤ ((1 - rho) * c / 2) ^ 2 := by
    exact (sq_le_sq₀ heps_nonneg hthreshold_nonneg).mpr (by simpa [epsilon₀] using heps)
  have hcoeff : epsilon ^ 2 / 2 ≤ (1 - rho) ^ 2 * c ^ 2 / 8 := by
    nlinarith
  have hu_exp :
      epsilon ^ 2 * u ^ 2 / 2 - (1 - rho) ^ 2 * c ^ 2 * u ^ 2 / 2 ≤
        -((1 - rho) ^ 2 * c ^ 2 * u ^ 2 / 4) := by
    have hmul := mul_nonneg (sub_nonneg.mpr hcoeff) (sq_nonneg u)
    nlinarith
  have hu_majorant :
      Real.exp (epsilon ^ 2 * u ^ 2 / 2) *
          Real.exp (-((1 - rho) ^ 2 * c ^ 2 * u ^ 2 / 2)) ≤
        Real.exp (-((1 - rho) ^ 2 * c ^ 2 * u ^ 2 / 4)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hu_exp
  have hsplit :
      Real.exp (-((1 - rho) ^ 2 * (c ^ 2 * u ^ 2 + v ^ 2) / 2)) =
        Real.exp (-((1 - rho) ^ 2 * c ^ 2 * u ^ 2 / 2)) *
          Real.exp (-((1 - rho) ^ 2 * v ^ 2 / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hv_majorant :
      Real.exp (-((1 - rho) ^ 2 * v ^ 2 / 2)) ≤
        Real.exp (-((1 - rho) ^ 2 * v ^ 2 / 4)) := by
    apply Real.exp_le_exp.mpr
    have hnonneg : 0 ≤ (1 - rho) ^ 2 * v ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  calc
    profileDensity profile epsilon (isolatedRescaling r epsilon u v) ≤
        (Real.exp (-r ^ 2 / 4) * Real.exp (epsilon ^ 2 * u ^ 2 / 2)) *
          Real.exp (-((1 - rho) ^ 2 * (c ^ 2 * u ^ 2 + v ^ 2) / 2)) := hproduct
    _ = Real.exp (-r ^ 2 / 4) *
          (Real.exp (epsilon ^ 2 * u ^ 2 / 2) *
            Real.exp (-((1 - rho) ^ 2 * c ^ 2 * u ^ 2 / 2))) *
          Real.exp (-((1 - rho) ^ 2 * v ^ 2 / 2)) := by rw [hsplit]; ring
    _ ≤ Real.exp (-r ^ 2 / 4) *
          Real.exp (-((1 - rho) ^ 2 * c ^ 2 * u ^ 2 / 4)) *
          Real.exp (-((1 - rho) ^ 2 * v ^ 2 / 4)) := by
      gcongr

/-- Named-majorant form of the preceding estimate. This removes no factor:
it merely prevents the later set-integral proof from restating a long
three-Gaussian product with a potentially different sign convention. -/
theorem exists_isolated_profileDensity_le_majorant
    (profile : UniformlySeparatedSimpleRootProfile) :
    ∃ c rho epsilon₀ : ℝ, 0 < c ∧ 0 < rho ∧ rho ≤ 1 / 4 ∧ 0 < epsilon₀ ∧
      ∀ ⦃r : ℝ⦄, r ∈ profile.roots → ∀ {epsilon u v : ℝ},
        0 < epsilon → epsilon ≤ epsilon₀ →
        |epsilon * u| ≤ rho → |epsilon * v| ≤ rho →
          profileDensity profile epsilon (isolatedRescaling r epsilon u v) ≤
            isolatedDensityMajorant c rho r (u, v) := by
  rcases exists_isolated_profileDensity_majorant profile with
    ⟨c, rho, epsilon₀, hc, hrho, hrho_quarter, hepsilon₀, hmajorant⟩
  refine ⟨c, rho, epsilon₀, hc, hrho, hrho_quarter, hepsilon₀, ?_⟩
  intro r hr epsilon u v hepsilon heps hu hv
  simpa [isolatedDensityMajorant] using hmajorant hr hepsilon heps hu hv

end

end VPSP.P2ProfileGaussianDensity

#print axioms VPSP.P2ProfileGaussianDensity.gaussianPrior_isolatedRescaling_le
#print axioms VPSP.P2ProfileGaussianDensity.exists_isolated_profileLikelihood_bound
#print axioms VPSP.P2ProfileGaussianDensity.exists_isolated_profileDensity_majorant
#print axioms VPSP.P2ProfileGaussianDensity.exists_isolated_profileDensity_le_majorant
