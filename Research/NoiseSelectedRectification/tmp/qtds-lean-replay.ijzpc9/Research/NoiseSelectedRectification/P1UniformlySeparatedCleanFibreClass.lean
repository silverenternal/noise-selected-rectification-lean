import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Nonperiodic uniformly-separated clean fibres

This module is the F-side enlargement of the periodic profile class.  It
does **not** carry charts, summability, a posterior law, or a limiting
measure as data.  Its assumptions are directly checkable statements about a
single residual profile `g` and its literal zero set.

For
`F_g(x,y) = (y g(x), y(y-1))`, the zero fibre is a noncompact rank-one sheet
and a uniformly separated (not necessarily periodic) family of rank-two
points.  The companion analytic proof derives the Gaussian root summability
from separation by packing, and then proves posterior selection.
-/

namespace VPSP.P1UniformlySeparatedCleanFibreClass

open Set

noncomputable section

/-- A nonperiodic `C³` profile with a literal, uniformly separated simple
root set.  Crucially, the global exterior condition is about the residual
itself: outside the stated root neighbourhoods `|g|` is bounded away from
zero.  It is not a posterior-tail or atlas condition. -/
structure UniformlySeparatedSimpleRootProfile where
  g : ℝ → ℝ
  contDiff_three : ContDiff ℝ 3 g
  roots : Set ℝ
  roots_nonempty : roots.Nonempty
  root_iff : ∀ x : ℝ, g x = 0 ↔ x ∈ roots
  /-- One literal physical radius controls disjoint root cells, local
coercivity, and the exterior residual gap.  Sharing this radius is essential:
separate unrelated radii could leave an uncontrolled low-energy annulus. -/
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

/-- The rank-one and rank-two pieces are physically disjoint. -/
theorem sheet_disjoint_isolatedFibre (profile : UniformlySeparatedSimpleRootProfile) :
    Disjoint sheet profile.isolatedFibre := by
  refine Set.disjoint_left.2 ?_
  intro z hz_sheet hz_isolated
  change z.2 = 0 at hz_sheet
  exact zero_ne_one (hz_sheet.symm.trans hz_isolated.1)

/-- The stated separation hypothesis supplies a usable positive physical
root-separation constant. -/
theorem exists_root_separation (profile : UniformlySeparatedSimpleRootProfile) :
    ∃ separation : ℝ, 0 < separation ∧ ∀ ⦃r s : ℝ⦄,
      r ∈ profile.roots → s ∈ profile.roots → r ≠ s → separation ≤ |r - s| :=
  by
    rcases profile.uniform_geometry with
      ⟨separation, _c, _rho, _eta, hsep, _hc, _hrho, _hrho_sep, _hrho_quarter,
        _heta, hseparated, _hcoercive, _hgap⟩
    exact ⟨separation, hsep, hseparated⟩

/-- The one-radius physical geometry package.  Exposing all three clauses
together prevents the local tube and its complement from being certified at
incompatible scales. -/
theorem exists_uniform_physical_geometry (profile : UniformlySeparatedSimpleRootProfile) :
    ∃ separation c rho eta : ℝ,
      0 < separation ∧ 0 < c ∧ 0 < rho ∧ rho < separation / 4 ∧ rho ≤ 1 / 4 ∧
      0 < eta ∧
      (∀ ⦃r s : ℝ⦄, r ∈ profile.roots → s ∈ profile.roots → r ≠ s →
        separation ≤ |r - s|) ∧
      (∀ ⦃r u : ℝ⦄, r ∈ profile.roots → |u| ≤ rho → c * |u| ≤ |profile.g (r + u)|) ∧
      (∀ x : ℝ, (∀ r ∈ profile.roots, rho ≤ |x - r|) → eta ≤ |profile.g x|) :=
  profile.uniform_geometry

/-- The stated literal exterior condition supplies a positive residual gap;
the theorem intentionally exposes the source-space quantifiers so it cannot
be misread as a posterior-tail assumption. -/
theorem exists_literal_exterior_gap (profile : UniformlySeparatedSimpleRootProfile) :
    ∃ rho eta : ℝ, 0 < rho ∧ 0 < eta ∧
      ∀ x : ℝ, (∀ r ∈ profile.roots, rho ≤ |x - r|) → eta ≤ |profile.g x| := by
  rcases profile.uniform_geometry with
    ⟨_separation, _c, rho, eta, _hsep, _hc, hrho, _hrho_sep, _hrho_quarter,
      heta, _hseparated, _hcoercive, hgap⟩
  exact ⟨rho, eta, hrho, heta, hgap⟩

end UniformlySeparatedSimpleRootProfile

end

end VPSP.P1UniformlySeparatedCleanFibreClass

#print axioms VPSP.P1UniformlySeparatedCleanFibreClass.UniformlySeparatedSimpleRootProfile.forward_eq_zero_iff
#print axioms VPSP.P1UniformlySeparatedCleanFibreClass.UniformlySeparatedSimpleRootProfile.isolated_energy_lower_of_local_coercivity
