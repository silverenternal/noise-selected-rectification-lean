import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Research.NoiseSelectedRectification.RadialTwistOUContractedRadialSurjectivity

/-!
# Off-balance vector surjectivity of the contracted radial twist

The scalar radial theorem gives a source radius whose output has any prescribed
Euclidean radius.  This file supplies the missing angular argument.  The
contracted centre is rotation-equivariant because its angular profile depends
only on `radiusSquared`; the rotation action is transitive on every Euclidean
circle.  Combining these facts lifts a radial root to a preimage of every
planar target, with an explicit source-radius bound.

No injectivity is claimed.  In particular, the theorem remains compatible
with radial folding even though the off-balance coercivity makes the map
proper and surjective.
-/

namespace VPSP.RadialTwistOUContractedSurjectivity

open Set
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.PlanarEnergyNormBridge
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedCoercivity
open VPSP.RadialTwistOUContractedRadialSurjectivity

noncomputable section

/-- Coordinate rotation agrees with multiplication by a unit complex number. -/
theorem complex_rotate (φ : ℝ) (y : ℝ × ℝ) :
    Complex.equivRealProd.symm (rotate φ y) =
      Complex.exp (φ * Complex.I) * Complex.equivRealProd.symm y := by
  apply Complex.ext
  all_goals simp [rotate, Complex.exp_mul_I] <;> ring

/-- Equal-modulus complex numbers differ by a rotation.  The zero circle is
handled separately so that no division or nonzero phase convention is hidden. -/
theorem complex_exists_phase_mul_eq
    {u v : ℂ} (hmod : ‖u‖ = ‖v‖) :
    ∃ φ : ℝ, Complex.exp (φ * Complex.I) * u = v := by
  rcases eq_or_ne u 0 with rfl | _hu
  · have hv : v = 0 := by simpa using hmod.symm
    exact ⟨0, by simp [hv]⟩
  · refine ⟨Complex.arg v - Complex.arg u, ?_⟩
    rw [Complex.ofReal_sub]
    have hu_phase := Complex.norm_mul_exp_arg_mul_I u
    have hv_phase := Complex.norm_mul_exp_arg_mul_I v
    calc
      Complex.exp ((Complex.arg v - Complex.arg u) * Complex.I) * u =
          Complex.exp ((Complex.arg v - Complex.arg u) * Complex.I) *
            (‖u‖ * Complex.exp (Complex.arg u * Complex.I)) := by rw [hu_phase]
      _ = ‖u‖ * (Complex.exp ((Complex.arg v - Complex.arg u) * Complex.I) *
            Complex.exp (Complex.arg u * Complex.I)) := by ring
      _ = ‖u‖ * Complex.exp (Complex.arg v * Complex.I) := by
        rw [← Complex.exp_add]
        congr 2
        ring
      _ = ‖v‖ * Complex.exp (Complex.arg v * Complex.I) := by rw [hmod]
      _ = v := hv_phase

/-- The planar rotation action is transitive on a Euclidean circle. -/
theorem exists_rotate_eq_of_radiusSquared_eq
    {y z : ℝ × ℝ} (hradius : radiusSquared y = radiusSquared z) :
    ∃ φ : ℝ, rotate φ y = z := by
  let u := Complex.equivRealProd.symm y
  let v := Complex.equivRealProd.symm z
  have hmod : ‖u‖ = ‖v‖ := by
    rw [Complex.norm_def, Complex.norm_def]
    congr 1
    simpa [u, v, Complex.normSq_apply, radiusSquared, pow_two] using hradius
  rcases complex_exists_phase_mul_eq hmod with ⟨φ, hφ⟩
  refine ⟨φ, ?_⟩
  apply Complex.equivRealProd.symm.injective
  rw [complex_rotate]
  exact hφ

/-- The implemented contracted centre is exactly rotation-equivariant.  This
uses the fact that its nonlinear angle depends only on the rotation-invariant
quantity `radiusSquared`. -/
theorem ouContractedInterpolation_rotate
    (κ c t φ : ℝ) (x : ℝ × ℝ) :
    ouContractedInterpolation κ c t (rotate φ x) =
      rotate φ (ouContractedInterpolation κ c t x) := by
  unfold ouContractedInterpolation affineRadialTwist radialTwist
  rw [radiusSquared_rotate]
  unfold rotate
  ext <;>
    simp [smul_eq_mul] <;>
    ring

/-- Squaring the scalar output modulus recovers the exact Euclidean output
energy at the canonical source point `(r,0)`. -/
theorem sq_contractedRadialOutputModulus
    {κ c t r : ℝ} (hc : c ≤ 1) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    contractedRadialOutputModulus κ c t r ^ 2 =
      radiusSquared (ouContractedInterpolation κ c t (r, 0)) := by
  let q := contractedIdentityCoefficient c t ^ 2 + t ^ 2 +
    2 * contractedIdentityCoefficient c t * t *
      Real.cos (affineProfile κ (r ^ 2))
  have hq : 0 ≤ q := by
    simpa [q] using radialCoefficient_nonneg
      (κ := κ) (c := c) (t := t) (r := r) hc ht₀ ht₁
  rw [radiusSquared_ouContractedInterpolation]
  unfold contractedRadialOutputModulus
  norm_num [radiusSquared]
  change (Real.sqrt q * r) ^ 2 = q * r ^ 2
  rw [mul_pow, Real.sq_sqrt hq]

/-- Quantitative vector surjectivity off the cancellation surface.  The source
has Euclidean radius at most `rho / |a-t|`, where `rho` is the Euclidean radius
of the target.  The same explicit bound also controls Mathlib's product norm. -/
theorem exists_preimage_with_radius_bound
    {κ c t : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (hgap : contractedIdentityCoefficient c t ≠ t)
    (z : ℝ × ℝ) :
    ∃ x : ℝ × ℝ,
      ouContractedInterpolation κ c t x = z ∧
      radiusSquared x ≤
        (Real.sqrt (radiusSquared z) /
          |contractedIdentityCoefficient c t - t|) ^ 2 ∧
      ‖x‖ ≤ Real.sqrt (radiusSquared z) /
        |contractedIdentityCoefficient c t - t| := by
  let rho := Real.sqrt (radiusSquared z)
  let g := |contractedIdentityCoefficient c t - t|
  have hz_nonneg : 0 ≤ radiusSquared z := by
    unfold radiusSquared
    positivity
  have hrho : 0 ≤ rho := Real.sqrt_nonneg _
  have hg : 0 < g := abs_pos.mpr (sub_ne_zero.mpr hgap)
  rcases exists_radius_le_of_off_balance hc.2 ht.1 ht.2.le hgap hrho
      (κ := κ) with ⟨r, ⟨hr_nonneg, hr_bound⟩, hr_image⟩
  let u : ℝ × ℝ := (r, 0)
  have houtput_radius :
      radiusSquared (ouContractedInterpolation κ c t u) =
        radiusSquared z := by
    have hsq := sq_contractedRadialOutputModulus
      (κ := κ) (c := c) (t := t) (r := r) hc.2 ht.1 ht.2.le
    have hrho_sq : rho ^ 2 = radiusSquared z := by
      dsimp [rho]
      exact Real.sq_sqrt hz_nonneg
    rw [hr_image] at hsq
    linarith
  rcases exists_rotate_eq_of_radiusSquared_eq houtput_radius with ⟨φ, hφ⟩
  let x := rotate φ u
  refine ⟨x, ?_, ?_, ?_⟩
  · dsimp [x]
    rw [ouContractedInterpolation_rotate]
    exact hφ
  · change radiusSquared (rotate φ u) ≤ _
    rw [radiusSquared_rotate]
    have hR : 0 ≤ rho / g := div_nonneg hrho hg.le
    have hrsq : r ^ 2 ≤ (rho / g) ^ 2 :=
      (sq_le_sq₀ hr_nonneg hR).2 hr_bound
    calc
      radiusSquared u = r ^ 2 := by simp [u, radiusSquared]
      _ ≤ (rho / g) ^ 2 := hrsq
      _ = (Real.sqrt (radiusSquared z) /
          |contractedIdentityCoefficient c t - t|) ^ 2 := by rfl
  · have hx_energy : ‖x‖ ^ 2 ≤ r ^ 2 := by
      calc
        ‖x‖ ^ 2 ≤ radiusSquared x := productNormSq_le_radiusSquared x
        _ = radiusSquared u := by
          simpa only [x] using radiusSquared_rotate φ u
        _ = r ^ 2 := by simp [u, radiusSquared]
    have hx_le_r : ‖x‖ ≤ r :=
      (sq_le_sq₀ (norm_nonneg x) hr_nonneg).1 hx_energy
    exact hx_le_r.trans (by simpa [rho, g] using hr_bound)

/-- Off the balance surface, the contracted centre is onto the plane. -/
theorem ouContractedInterpolation_surjective
    {κ c t : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (hgap : contractedIdentityCoefficient c t ≠ t) :
    Function.Surjective (ouContractedInterpolation κ c t) := by
  intro z
  rcases exists_preimage_with_radius_bound hc ht hgap z with ⟨x, hx, _⟩
  exact ⟨x, hx⟩

end

end VPSP.RadialTwistOUContractedSurjectivity

#print axioms VPSP.RadialTwistOUContractedSurjectivity.ouContractedInterpolation_rotate
#print axioms VPSP.RadialTwistOUContractedSurjectivity.exists_preimage_with_radius_bound
#print axioms VPSP.RadialTwistOUContractedSurjectivity.ouContractedInterpolation_surjective
