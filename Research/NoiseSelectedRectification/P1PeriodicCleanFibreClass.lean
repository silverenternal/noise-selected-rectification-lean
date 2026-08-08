import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Data.Finset.Basic

/-!
# A controlled noncompact clean-fibre class

This module fixes the candidate general class selected in G0.  It is not a
posterior-law theorem yet.  Its role is to prevent the P1 programme from
silently reverting to one sinusoidal example or to an abstract certified
atlas interface.

For a periodic `C^3` profile `g` whose zero set is a finite collection of
simple roots modulo the period, consider

`F_g(x,y) = (y * g(x), y * (y - 1))`.

The zero fibre has a noncompact rank-one sheet `y = 0` and a countable,
periodically repeated family of rank-two points `(r + n P, 1)`.  All
conditions in `PeriodicSimpleRootProfile` are statements about `g` itself;
the later G1--G3 work must derive the normal charts, physical allocation,
Gaussian tail, and posterior law from them.  In particular, this structure
does not contain an atlas, a `Summable` datum, trace data, or a posterior
limit as a field.
-/

namespace VPSP.P1PeriodicCleanFibreClass

open Set

noncomputable section

/-- A periodic profile with finitely many globally classified, uniformly
simple roots in one period.  The global root catalogue is a condition on the
one-dimensional residual `g`, not a chart or posterior assumption. -/
structure PeriodicSimpleRootProfile where
  g : ℝ → ℝ
  period : ℝ
  period_pos : 0 < period
  /-- Kept in pointwise form so the class has no hidden dependence on a
  library-specific periodicity alias. -/
  periodic : ∀ x : ℝ, g (x + period) = g x
  contDiff_three : ContDiff ℝ 3 g
  roots : Finset ℝ
  roots_nonempty : roots.Nonempty
  roots_in_period : ∀ r ∈ roots, 0 ≤ r ∧ r < period
  root_catalogue : ∀ x : ℝ,
    g x = 0 ↔ ∃ n : ℤ, ∃ r ∈ roots, x = r + (n : ℝ) * period
  root_derivative_lower : ∃ gamma : ℝ, 0 < gamma ∧ ∀ x : ℝ,
    g x = 0 → gamma ≤ |deriv g x|

namespace PeriodicSimpleRootProfile

/-- The countable repeated root set, retained as an explicit set rather than
as an informal phrase such as “periodic roots”. -/
def repeatedRoots (profile : PeriodicSimpleRootProfile) : Set ℝ :=
  {x | ∃ n : ℤ, ∃ r ∈ profile.roots, x = r + (n : ℝ) * profile.period}

/-- The literal source-space location of the `n`-th translate of a root
representative.  This is deliberately distinct from a chart label. -/
def periodicRootPoint (profile : PeriodicSimpleRootProfile) (r : ℝ) (n : ℤ) : ℝ :=
  r + (n : ℝ) * profile.period

theorem mem_repeatedRoots_iff (profile : PeriodicSimpleRootProfile) (x : ℝ) :
    x ∈ profile.repeatedRoots ↔ profile.g x = 0 := by
  simpa [repeatedRoots] using (profile.root_catalogue x).symm

theorem periodicRootPoint_mem_repeatedRoots (profile : PeriodicSimpleRootProfile)
    {r : ℝ} (hr : r ∈ profile.roots) (n : ℤ) :
    profile.periodicRootPoint r n ∈ profile.repeatedRoots := by
  exact ⟨n, r, hr, rfl⟩

theorem periodicRootPoint_is_root (profile : PeriodicSimpleRootProfile)
    {r : ℝ} (hr : r ∈ profile.roots) (n : ℤ) :
    profile.g (profile.periodicRootPoint r n) = 0 := by
  exact (profile.mem_repeatedRoots_iff _).1
    (profile.periodicRootPoint_mem_repeatedRoots hr n)

/-- Periodicity of the profile propagates to its ordinary derivative.  This
is the first uniformity step needed to turn finitely many root neighbourhoods
in one period into a global simple-root scale. -/
theorem deriv_periodic (profile : PeriodicSimpleRootProfile) (x : ℝ) :
    deriv profile.g (x + profile.period) = deriv profile.g x := by
  have hfun : (fun t : ℝ => profile.g (t + profile.period)) = profile.g := by
    funext t
    exact profile.periodic t
  have hderiv := congrFun (congrArg deriv hfun) x
  simpa only [deriv_comp_add_const] using hderiv

/-- The profile's forward map.  It is a genuine family of maps, not the
single `sin (pi*x)` witness. -/
def forward (profile : PeriodicSimpleRootProfile) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2 * profile.g z.1, z.2 * (z.2 - 1))

/-- Squared residual energy for the family.  This is the real likelihood
energy, so the normal estimates below can later feed a posterior bound rather
than merely a differential-topology description. -/
def energy (profile : PeriodicSimpleRootProfile) (z : ℝ × ℝ) : ℝ :=
  (profile.forward z).1 ^ 2 + (profile.forward z).2 ^ 2

/-- Exact normal decomposition at every point of the noncompact sheet. -/
theorem forward_sheet_normal_form (profile : PeriodicSimpleRootProfile) (s h : ℝ) :
    profile.forward (s, h) = h • (profile.g s, -1) + (0, h ^ 2) := by
  apply Prod.ext
  · simp [forward, smul_eq_mul]
  · simp [forward, smul_eq_mul]
    ring

/-- The sheet energy retains its nonlinear second component exactly. -/
theorem energy_on_sheet (profile : PeriodicSimpleRootProfile) (s h : ℝ) :
    profile.energy (s, h) = h ^ 2 * (profile.g s ^ 2 + (h - 1) ^ 2) := by
  simp only [energy, forward]
  ring

/-- A global, geometry-derived normal lower bound along the whole noncompact
sheet.  No period-cell sum or chart envelope is used here. -/
theorem sheet_energy_lower_bound (profile : PeriodicSimpleRootProfile)
    {s h : ℝ} (hh : |h| ≤ 1 / 2) :
    h ^ 2 / 4 ≤ profile.energy (s, h) := by
  rw [profile.energy_on_sheet]
  have hinterval : -(1 / 2 : ℝ) ≤ h ∧ h ≤ 1 / 2 := abs_le.mp hh
  have hsq : (1 / 4 : ℝ) ≤ (h - 1) ^ 2 := by
    nlinarith [sq_nonneg (h + 1 / 2)]
  have hfactor : (1 / 4 : ℝ) ≤ profile.g s ^ 2 + (h - 1) ^ 2 := by
    nlinarith [sq_nonneg (profile.g s)]
  nlinarith [mul_le_mul_of_nonneg_left hfactor (sq_nonneg h)]

/-- Physical normal coordinates centred at a specified periodic root.  The
base coordinate is intentionally literal (`r + u`), rather than a projected
residual coordinate, so later change-of-variables arguments remain about the
original map `F_g`. -/
def isolatedTubeCoordinate (r u v : ℝ) : ℝ × ℝ := (r + u, 1 + v)

/-- Exact residual normal form in a tube based at `r`; when `g r = 0` this
is the tube of an isolated fibre point. -/
theorem forward_isolated_normal_form (profile : PeriodicSimpleRootProfile)
    (r u v : ℝ) :
    profile.forward (isolatedTubeCoordinate r u v) =
      ((1 + v) * profile.g (r + u), v * (1 + v)) := by
  apply Prod.ext
  · simp [forward, isolatedTubeCoordinate]
  · simp [forward, isolatedTubeCoordinate]
    ring

/-- The corresponding true likelihood energy.  This separates the only
profile-dependent scale, `g(r+u)`, from a universal vertical factor. -/
theorem energy_at_isolated (profile : PeriodicSimpleRootProfile)
    (r u v : ℝ) :
    profile.energy (isolatedTubeCoordinate r u v) =
      (1 + v) ^ 2 * (profile.g (r + u) ^ 2 + v ^ 2) := by
  rw [energy, profile.forward_isolated_normal_form]
  ring

/-- The isolated normal form evaluated at a genuine periodic fibre point. -/
theorem energy_at_periodic_root (profile : PeriodicSimpleRootProfile)
    {r : ℝ} (_hr : r ∈ profile.roots) (n : ℤ) (u v : ℝ) :
    profile.energy (isolatedTubeCoordinate (profile.periodicRootPoint r n) u v) =
      (1 + v) ^ 2 * (profile.g (profile.periodicRootPoint r n + u) ^ 2 + v ^ 2) := by
  exact profile.energy_at_isolated _ _ _

/-- Algebraic endpoint of the P1 simple-root lemma.  `local_coercivity` is
not a profile field: P1 derives it uniformly from finite periodic simple
roots.  Once derived, this theorem turns it into a true two-normal lower
bound for the original likelihood energy in each literal isolated cell. -/
theorem isolated_energy_lower_of_local_coercivity
    (profile : PeriodicSimpleRootProfile) {r c delta u v : ℝ}
    (hc : 0 ≤ c) (hdelta : delta ≤ 1 / 2)
    (hv : |v| ≤ delta)
    (local_coercivity : c * |u| ≤ |profile.g (r + u)|) :
    (1 - delta) ^ 2 * (c ^ 2 * u ^ 2 + v ^ 2) ≤
      profile.energy (isolatedTubeCoordinate r u v) := by
  rw [profile.energy_at_isolated]
  have hscale_nonneg : 0 ≤ (1 - delta) ^ 2 := sq_nonneg _
  have hcore_nonneg : 0 ≤ c ^ 2 * u ^ 2 + v ^ 2 := by positivity
  have hg_sq : c ^ 2 * u ^ 2 ≤ profile.g (r + u) ^ 2 := by
    have hleft_nonneg : 0 ≤ c * |u| := mul_nonneg hc (abs_nonneg _)
    have hsquared : (c * |u|) ^ 2 ≤ |profile.g (r + u)| ^ 2 := by
      exact (sq_le_sq₀ hleft_nonneg (abs_nonneg _)).mpr local_coercivity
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

/-- P1's reusable isolated-cell lower bound at a genuine member of the
countable fibre.  The only analytic input is the local coercivity which P1
must derive from the finite periodic simple-root hypothesis. -/
theorem periodic_root_energy_lower_of_local_coercivity
    (profile : PeriodicSimpleRootProfile) {r c delta u v : ℝ}
    (_hr : r ∈ profile.roots) (n : ℤ) (hc : 0 ≤ c) (hdelta : delta ≤ 1 / 2)
    (hv : |v| ≤ delta)
    (local_coercivity : c * |u| ≤
      |profile.g (profile.periodicRootPoint r n + u)|) :
    (1 - delta) ^ 2 * (c ^ 2 * u ^ 2 + v ^ 2) ≤
      profile.energy (isolatedTubeCoordinate (profile.periodicRootPoint r n) u v) := by
  exact profile.isolated_energy_lower_of_local_coercivity hc hdelta hv local_coercivity

/-- The noncompact lowest-codimension component. -/
def sheet : Set (ℝ × ℝ) := {z | z.2 = 0}

/-- The periodically repeated isolated components. -/
def isolatedFibre (profile : PeriodicSimpleRootProfile) : Set (ℝ × ℝ) :=
  {z | z.2 = 1 ∧ z.1 ∈ profile.repeatedRoots}

/-- Every root representative produces an entire integer family of literal
zero-fibre points.  This is the countable geometry to be accounted for in
G2; it is not a chart index postulated by a later posterior theorem. -/
theorem repeated_root_point_mem_isolatedFibre (profile : PeriodicSimpleRootProfile)
    {r : ℝ} (hr : r ∈ profile.roots) (n : ℤ) :
    (r + (n : ℝ) * profile.period, 1) ∈ profile.isolatedFibre := by
  constructor
  · norm_num
  · exact ⟨n, r, hr, rfl⟩

/-- The sheet and the isolated family are genuinely distinct components.
This tiny fact matters: later selection must be proved by evidence scaling,
not by silently identifying the rank-two family with the sheet. -/
theorem sheet_disjoint_isolatedFibre (profile : PeriodicSimpleRootProfile) :
    Disjoint sheet profile.isolatedFibre := by
  refine Set.disjoint_left.2 ?_
  intro z hz_sheet hz_isolated
  change z.2 = 0 at hz_sheet
  exact zero_ne_one (hz_sheet.symm.trans hz_isolated.1)

/-- Exact zero-fibre decomposition before any asymptotic calculation. -/
theorem forward_eq_zero_iff (profile : PeriodicSimpleRootProfile) (z : ℝ × ℝ) :
    profile.forward z = ((0 : ℝ), (0 : ℝ)) ↔
      z ∈ sheet ∪ profile.isolatedFibre := by
  constructor
  · intro hz
    have hsecond : z.2 * (z.2 - 1) = 0 := by
      exact congrArg Prod.snd hz
    rcases mul_eq_zero.mp hsecond with hy | hy
    · left
      exact hy
    · right
      have hyone : z.2 = 1 := by linarith
      refine ⟨hyone, ?_⟩
      have hfirst : z.2 * profile.g z.1 = 0 := by
        exact congrArg Prod.fst hz
      have hgzero : profile.g z.1 = 0 := by
        rw [hyone] at hfirst
        simpa using hfirst
      exact (profile.mem_repeatedRoots_iff z.1).2 hgzero
  · intro hz
    rcases hz with hy | hpoint
    · change z.2 = 0 at hy
      simp [forward, hy]
    · rcases hpoint with ⟨hyone, hxroot⟩
      have hgzero : profile.g z.1 = 0 :=
        (profile.mem_repeatedRoots_iff z.1).1 hxroot
      simp [forward, hyone, hgzero]

theorem forward_zeroFibre_eq (profile : PeriodicSimpleRootProfile) :
    {z : ℝ × ℝ | profile.forward z = ((0 : ℝ), (0 : ℝ))} =
      sheet ∪ profile.isolatedFibre := by
  ext z
  exact profile.forward_eq_zero_iff z

end PeriodicSimpleRootProfile

end

end VPSP.P1PeriodicCleanFibreClass

#print axioms VPSP.P1PeriodicCleanFibreClass.PeriodicSimpleRootProfile.forward_eq_zero_iff
