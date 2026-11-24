import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# QTDS Lean core: residual identities and zero-fibre decomposition

This module checks selected algebraic identities for the map
`F_g(x,y) = (y g(x), y(y-1))` under the profile hypotheses encoded in
`UniformlySeparatedSimpleRootProfile`. Those hypotheses are inputs: no concrete
profile is constructed or shown to satisfy them here.

The checked results are limited to the literal zero-fibre decomposition, the
two residual-energy identities, a sheet energy lower bound, and a quadratic
lower bound for an isolated tube conditional on a local coercivity premise.
This module does not prove cell disjointness, countable-root summability,
likelihood integration, posterior convergence, or any basin, parabolic,
crossover, or entrance-time result in the article. The regularity and
nonemptiness fields are retained to match the article's profile-class contract;
they are not needed in the proofs in this module.
-/

namespace QTDSLeanCore

open Set

noncomputable section

/-- A `C³` profile with an exact root-set predicate and explicit uniform
separation, local coercivity, and exterior-residual hypotheses. These are
assumed data; this structure does not assert that any example instantiates
them. -/
structure UniformlySeparatedSimpleRootProfile where
  g : ℝ → ℝ
  contDiff_three : ContDiff ℝ 3 g
  roots : Set ℝ
  roots_nonempty : roots.Nonempty
  root_iff : ∀ x : ℝ, g x = 0 ↔ x ∈ roots
  /-- One positive radius is shared by the stated separation, local
coercivity, and exterior-residual assumptions. This is a profile assumption;
cell disjointness and packing are not proved by this field declaration. -/
  uniform_geometry : ∃ separation c rho eta : ℝ,
    0 < separation ∧ 0 < c ∧ 0 < rho ∧ rho < separation / 4 ∧ rho ≤ 1 / 4 ∧
    0 < eta ∧
    (∀ ⦃r s : ℝ⦄, r ∈ roots → s ∈ roots → r ≠ s → separation ≤ |r - s|) ∧
    (∀ ⦃r u : ℝ⦄, r ∈ roots → |u| ≤ rho → c * |u| ≤ |g (r + u)|) ∧
    (∀ x : ℝ, (∀ r ∈ roots, rho ≤ |x - r|) → eta ≤ |g x|)

namespace UniformlySeparatedSimpleRootProfile

/-- The genuine two-dimensional forward residual. -/
def forward (profile : UniformlySeparatedSimpleRootProfile) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2 * profile.g z.1, z.2 * (z.2 - 1))

/-- Genuine squared likelihood energy. -/
def energy (profile : UniformlySeparatedSimpleRootProfile) (z : ℝ × ℝ) : ℝ :=
  (profile.forward z).1 ^ 2 + (profile.forward z).2 ^ 2

/-- The noncompact least-codimension component. -/
def sheet : Set (ℝ × ℝ) := {z | z.2 = 0}

/-- The actual higher-codimension component, indexed by physical roots rather
than by an artificial chart enumeration. -/
def isolatedFibre (profile : UniformlySeparatedSimpleRootProfile) : Set (ℝ × ℝ) :=
  {z | z.2 = 1 ∧ z.1 ∈ profile.roots}

/-- Exact normal form along the sheet. -/
theorem forward_sheet_normal_form (profile : UniformlySeparatedSimpleRootProfile)
    (s h : ℝ) :
    profile.forward (s, h) = h • (profile.g s, -1) + (0, h ^ 2) := by
  apply Prod.ext
  · simp [forward, smul_eq_mul]
  · simp [forward, smul_eq_mul]
    ring

/-- Sheet energy retains the nonlinear vertical correction exactly. -/
theorem energy_on_sheet (profile : UniformlySeparatedSimpleRootProfile) (s h : ℝ) :
    profile.energy (s, h) = h ^ 2 * (profile.g s ^ 2 + (h - 1) ^ 2) := by
  simp only [energy, forward]
  ring

/-- A profile-independent rank-one normal lower bound. -/
theorem sheet_energy_lower_bound (profile : UniformlySeparatedSimpleRootProfile)
    {s h : ℝ} (hh : |h| ≤ 1 / 2) : h ^ 2 / 4 ≤ profile.energy (s, h) := by
  rw [profile.energy_on_sheet]
  have hinterval : -(1 / 2 : ℝ) ≤ h ∧ h ≤ 1 / 2 := abs_le.mp hh
  have hsq : (1 / 4 : ℝ) ≤ (h - 1) ^ 2 := by
    nlinarith [sq_nonneg (h + 1 / 2)]
  have hfactor : (1 / 4 : ℝ) ≤ profile.g s ^ 2 + (h - 1) ^ 2 := by
    nlinarith [sq_nonneg (profile.g s)]
  nlinarith [mul_le_mul_of_nonneg_left hfactor (sq_nonneg h)]

/-- Literal tube coordinates at a physical root. -/
def isolatedTubeCoordinate (r u v : ℝ) : ℝ × ℝ := (r + u, 1 + v)

/-- Exact two-normal residual form. -/
theorem forward_isolated_normal_form (profile : UniformlySeparatedSimpleRootProfile)
    (r u v : ℝ) :
    profile.forward (isolatedTubeCoordinate r u v) =
      ((1 + v) * profile.g (r + u), v * (1 + v)) := by
  apply Prod.ext
  · simp [forward, isolatedTubeCoordinate]
  · simp [forward, isolatedTubeCoordinate]
    ring

/-- Exact two-normal likelihood energy. -/
theorem energy_at_isolated (profile : UniformlySeparatedSimpleRootProfile)
    (r u v : ℝ) :
    profile.energy (isolatedTubeCoordinate r u v) =
      (1 + v) ^ 2 * (profile.g (r + u) ^ 2 + v ^ 2) := by
  rw [energy, profile.forward_isolated_normal_form]
  ring

/-- The F-side local-coercivity condition supplies a genuine rank-two lower
bound in every physical isolated tube. -/
theorem isolated_energy_lower_of_local_coercivity
    (profile : UniformlySeparatedSimpleRootProfile) {r c delta u v : ℝ}
    (hc : 0 ≤ c) (hdelta : delta ≤ 1 / 2) (hv : |v| ≤ delta)
    (hcoercive : c * |u| ≤ |profile.g (r + u)|) :
    (1 - delta) ^ 2 * (c ^ 2 * u ^ 2 + v ^ 2) ≤
      profile.energy (isolatedTubeCoordinate r u v) := by
  rw [profile.energy_at_isolated]
  have hscale_nonneg : 0 ≤ (1 - delta) ^ 2 := sq_nonneg _
  have hg_sq : c ^ 2 * u ^ 2 ≤ profile.g (r + u) ^ 2 := by
    have hleft_nonneg : 0 ≤ c * |u| := mul_nonneg hc (abs_nonneg _)
    have hsquared : (c * |u|) ^ 2 ≤ |profile.g (r + u)| ^ 2 :=
      (sq_le_sq₀ hleft_nonneg (abs_nonneg _)).mpr hcoercive
    simpa [sq_abs, mul_pow] using hsquared
  have hcore : c ^ 2 * u ^ 2 + v ^ 2 ≤ profile.g (r + u) ^ 2 + v ^ 2 := by
    linarith
  have hfactor : (1 - delta) ^ 2 ≤ (1 + v) ^ 2 := by
    have hv_lower : -delta ≤ v := (abs_le.mp hv).1
    nlinarith [sq_nonneg (v + delta)]
  calc
    (1 - delta) ^ 2 * (c ^ 2 * u ^ 2 + v ^ 2) ≤
        (1 - delta) ^ 2 * (profile.g (r + u) ^ 2 + v ^ 2) :=
      mul_le_mul_of_nonneg_left hcore hscale_nonneg
    _ ≤ (1 + v) ^ 2 * (profile.g (r + u) ^ 2 + v ^ 2) :=
      mul_le_mul_of_nonneg_right hfactor (by positivity)

/-- The literal zero fibre has exactly two geometric pieces. -/
theorem forward_eq_zero_iff (profile : UniformlySeparatedSimpleRootProfile) (z : ℝ × ℝ) :
    profile.forward z = ((0 : ℝ), (0 : ℝ)) ↔
      z ∈ sheet ∪ profile.isolatedFibre := by
  constructor
  · intro hz
    have hsecond : z.2 * (z.2 - 1) = 0 := congrArg Prod.snd hz
    rcases mul_eq_zero.mp hsecond with hy | hy
    · exact Or.inl hy
    · right
      have hyone : z.2 = 1 := by linarith
      refine ⟨hyone, ?_⟩
      have hfirst : z.2 * profile.g z.1 = 0 := congrArg Prod.fst hz
      rw [hyone] at hfirst
      exact (profile.root_iff z.1).1 (by simpa using hfirst)
  · intro hz
    rcases hz with hy | hpoint
    · change z.2 = 0 at hy
      simp [forward, hy]
    · rcases hpoint with ⟨hyone, hxroot⟩
      have hgzero : profile.g z.1 = 0 := (profile.root_iff z.1).2 hxroot
      simp [forward, hyone, hgzero]

end UniformlySeparatedSimpleRootProfile

end QTDSLeanCore

#print axioms QTDSLeanCore.UniformlySeparatedSimpleRootProfile.forward_eq_zero_iff
#print axioms QTDSLeanCore.UniformlySeparatedSimpleRootProfile.isolated_energy_lower_of_local_coercivity
