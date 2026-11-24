import Research.NoiseSelectedRectification.P1PeriodicCleanFibreClass
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Research.NoiseSelectedRectification.P1TwoNormalGaussianMass

/-! F-side geometry toward a profile-class two-term theorem. -/

namespace VPSP.N2ProfileClassFGeometry20260927

open Filter Topology MeasureTheory Set
open VPSP.P1PeriodicCleanFibreClass
open VPSP.P1PeriodicCleanFibreClass.PeriodicSimpleRootProfile
open VPSP.P1TwoNormalGaussianMass

noncomputable section

/-- A simple root gives an honest source-space coercivity radius.  The radius
is derived from the derivative of the residual, not supplied by an atlas. -/
theorem exists_local_root_coercivity (profile : PeriodicSimpleRootProfile)
    {r : ℝ} (hr : profile.g r = 0) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧
      ∀ u : ℝ, |u| < δ → c * |u| ≤ |profile.g (r + u)| := by
  obtain ⟨γ, hγ, hderiv⟩ := profile.root_derivative_lower
  let d : ℝ := deriv profile.g r
  have hd : γ ≤ |d| := hderiv r hr
  have hdiff : DifferentiableAt ℝ profile.g r :=
    profile.contDiff_three.differentiable (by norm_num) r
  have hcont : ContinuousAt (dslope profile.g r) r :=
    continuousAt_dslope_same.mpr hdiff
  have hnear : ∀ᶠ x : ℝ in 𝓝 r, |dslope profile.g r x - d| < γ / 2 := by
    have hopen : IsOpen {x : ℝ | |x - d| < γ / 2} :=
      isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
    exact hcont.eventually (hopen.mem_nhds (by
      simpa [d, dslope_same] using (show (0 : ℝ) < γ / 2 by linarith)))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨δ, γ / 2, hδ, by linarith, ?_⟩
  intro u hu
  have hx : r + u ∈ Metric.ball r δ := by
    simpa [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left] using hu
  have hslope : |dslope profile.g r (r + u) - d| < γ / 2 := hball hx
  have hlow : γ / 2 ≤ |dslope profile.g r (r + u)| := by
    have htri := abs_sub_abs_le_abs_sub d (dslope profile.g r (r + u))
    rw [abs_sub_comm] at htri
    linarith
  have hid : u * dslope profile.g r (r + u) = profile.g (r + u) := by
    have h := sub_smul_dslope profile.g r (r + u)
    simpa [hr, smul_eq_mul] using h
  calc
    γ / 2 * |u| ≤ |dslope profile.g r (r + u)| * |u| :=
      mul_le_mul_of_nonneg_right hlow (abs_nonneg _)
    _ = |profile.g (r + u)| := by rw [mul_comm, ← abs_mul, hid]

/-- The one-period finite root list admits one radius and one slope for every
root representative.  This removes the local-coercivity interface present in
the older profile geometry module. -/
theorem exists_uniform_representative_coercivity
    (profile : PeriodicSimpleRootProfile) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧
      ∀ r ∈ profile.roots, ∀ u : ℝ,
        |u| < δ → c * |u| ≤ |profile.g (r + u)| := by
  classical
  suffices h : ∀ S : Finset ℝ, (∀ r ∈ S, profile.g r = 0) →
      ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧
        ∀ r ∈ S, ∀ u : ℝ, |u| < δ → c * |u| ≤ |profile.g (r + u)| by
    exact h profile.roots (fun r hr => by
      simpa [periodicRootPoint] using profile.periodicRootPoint_is_root hr 0)
  intro S
  induction S using Finset.induction_on with
  | empty =>
      intro _
      exact ⟨1, 1, by norm_num, by norm_num, by simp⟩
  | @insert r S hr ih =>
      intro hroots
      have hroot : profile.g r = 0 := hroots r (Finset.mem_insert_self ..)
      obtain ⟨δr, cr, hδr, hcr, hlocal⟩ :=
        exists_local_root_coercivity profile hroot
      obtain ⟨δs, cs, hδs, hcs, hrest⟩ := ih (fun t ht =>
        hroots t (Finset.mem_insert_of_mem ht))
      refine ⟨min δr δs, min cr cs, lt_min hδr hδs,
        lt_min hcr hcs, ?_⟩
      intro t ht u hu
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact (mul_le_mul_of_nonneg_right (min_le_left cr cs) (abs_nonneg u)).trans
          (hlocal u (lt_of_lt_of_le hu (min_le_left δr δs)))
      · exact (mul_le_mul_of_nonneg_right (min_le_right cr cs) (abs_nonneg u)).trans
          (hrest t ht u (lt_of_lt_of_le hu (min_le_right δr δs)))

/-- Periodicity propagates the finite-root radius to the entire countable
root fibre, independently of the integer label. -/
theorem exists_uniform_periodic_root_coercivity
    (profile : PeriodicSimpleRootProfile) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧
      ∀ r ∈ profile.roots, ∀ n : ℤ, ∀ u : ℝ,
        |u| < δ → c * |u| ≤
          |profile.g (profile.periodicRootPoint r n + u)| := by
  obtain ⟨δ, c, hδ, hc, hbase⟩ := exists_uniform_representative_coercivity profile
  refine ⟨δ, c, hδ, hc, ?_⟩
  intro r hr n u hu
  have hperiod : Function.Periodic profile.g profile.period := profile.periodic
  have heq : profile.g (profile.periodicRootPoint r n + u) = profile.g (r + u) := by
    have h := (hperiod.int_mul n) (r + u)
    convert h using 1; simp [periodicRootPoint, mul_comm, add_assoc, add_left_comm, add_comm]
  rw [heq]
  exact hbase r hr u hu

/-- F-side normal coercivity on every repeated physical cell, with a single
radius and a single constant derived from the profile's hypotheses. -/
theorem exists_uniform_isolated_energy_bound
    (profile : PeriodicSimpleRootProfile) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ δ ≤ 1 / 2 ∧
      ∀ r ∈ profile.roots, ∀ n : ℤ, ∀ u v : ℝ,
        |u| < δ → |v| < δ →
          (1 - δ) ^ 2 * (c ^ 2 * u ^ 2 + v ^ 2) ≤
            profile.energy (isolatedTubeCoordinate
              (profile.periodicRootPoint r n) u v) := by
  obtain ⟨δ₀, c, hδ₀, hc, hcoercive⟩ :=
    exists_uniform_periodic_root_coercivity profile
  let δ := min δ₀ (1 / 2)
  refine ⟨δ, c, lt_min hδ₀ (by norm_num), hc, min_le_right .., ?_⟩
  intro r hr n u v hu hv
  exact profile.periodic_root_energy_lower_of_local_coercivity hr n hc.le
    (min_le_right ..) hv.le
    (hcoercive r hr n u (lt_of_lt_of_le hu (min_le_left ..)))

/-- The geometry gives a common rescaled likelihood envelope for every
countable isolated cell. This is the precise normal majorant needed before
the separate Gaussian lattice prior is summed. -/
theorem exists_uniform_rescaled_likelihood_envelope
    (profile : PeriodicSimpleRootProfile) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧
      ∀ r ∈ profile.roots, ∀ n : ℤ, ∀ ε u v : ℝ,
        0 < ε → |ε * u| < δ → |ε * v| < δ →
          Real.exp (-profile.energy (isolatedTubeCoordinate
              (profile.periodicRootPoint r n) (ε * u) (ε * v)) / (2 * ε ^ 2)) ≤
            Real.exp (-((1 - δ) ^ 2 * (c ^ 2 * u ^ 2 + v ^ 2)) / 2) := by
  obtain ⟨δ, c, hδ, hc, _hδhalf, henergy⟩ :=
    exists_uniform_isolated_energy_bound profile
  refine ⟨δ, c, hδ, hc, ?_⟩
  intro r hr n ε u v hε hu hv
  apply Real.exp_le_exp.mpr
  have h := henergy r hr n (ε * u) (ε * v) hu hv
  have hεsq : 0 < 2 * ε ^ 2 := by positivity
  have hscaled :
      (1 - δ) ^ 2 * (c ^ 2 * (ε * u) ^ 2 + (ε * v) ^ 2) =
        ε ^ 2 * ((1 - δ) ^ 2 * (c ^ 2 * u ^ 2 + v ^ 2)) := by ring
  rw [hscaled] at h
  calc
    -profile.energy (isolatedTubeCoordinate
        (profile.periodicRootPoint r n) (ε * u) (ε * v)) / (2 * ε ^ 2) ≤
        -(ε ^ 2 * ((1 - δ) ^ 2 * (c ^ 2 * u ^ 2 + v ^ 2))) / (2 * ε ^ 2) :=
      div_le_div_of_nonneg_right (neg_le_neg h) hεsq.le
    _ = -((1 - δ) ^ 2 * (c ^ 2 * u ^ 2 + v ^ 2)) / 2 := by
      field_simp [ne_of_gt hε]

/-- The actual rescaled sheet integrand before Gaussian normalization. -/
def sheetScaledKernel (profile : PeriodicSimpleRootProfile)
    (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-(p.1 ^ 2 + (ε * p.2) ^ 2) / 2) *
    Real.exp (-(p.2 ^ 2 *
      (profile.g p.1 ^ 2 + (ε * p.2 - 1) ^ 2)) / 2)

/-- A profile-independent physical Gaussian majorant on the entire rescaled
sheet window. The bound is simultaneous in the noncompact tangent coordinate
and the normal coordinate. -/
theorem sheetScaledKernel_le_gaussian (profile : PeriodicSimpleRootProfile)
    {ε : ℝ} {p : ℝ × ℝ} (hwindow : |ε * p.2| ≤ 1 / 2) :
    sheetScaledKernel profile ε p ≤
      Real.exp (-(p.1 ^ 2) / 2) * Real.exp (-(p.2 ^ 2) / 8) := by
  have hprior : -(p.1 ^ 2 + (ε * p.2) ^ 2) / 2 ≤ -(p.1 ^ 2) / 2 := by
    nlinarith [sq_nonneg (ε * p.2)]
  have hh : (1 / 4 : ℝ) ≤ (ε * p.2 - 1) ^ 2 := by
    have hlo : -(1 / 2 : ℝ) ≤ ε * p.2 := (abs_le.mp hwindow).1
    have hhi : ε * p.2 ≤ 1 / 2 := (abs_le.mp hwindow).2
    nlinarith [sq_nonneg (ε * p.2 + 1 / 2)]
  have henergy : -(p.2 ^ 2 *
      (profile.g p.1 ^ 2 + (ε * p.2 - 1) ^ 2)) / 2 ≤ -(p.2 ^ 2) / 8 := by
    have hproduct := mul_le_mul_of_nonneg_left hh (sq_nonneg p.2)
    nlinarith [sq_nonneg (profile.g p.1), sq_nonneg p.2,
      mul_nonneg (sq_nonneg p.2) (sq_nonneg (profile.g p.1))]
  unfold sheetScaledKernel
  exact mul_le_mul (Real.exp_le_exp.mpr hprior) (Real.exp_le_exp.mpr henergy)
    (Real.exp_nonneg _) (Real.exp_nonneg _)

/-- The sheet kernel has the expected pointwise Gaussian limit for every
profile, independently of any cell allocation. -/
theorem sheetScaledKernel_tendsto (profile : PeriodicSimpleRootProfile)
    (p : ℝ × ℝ) :
    Tendsto (fun ε : ℝ => sheetScaledKernel profile ε p)
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.exp (-(p.1 ^ 2) / 2) *
        Real.exp (-(p.2 ^ 2 * (profile.g p.1 ^ 2 + 1)) / 2))) := by
  have hcont : Continuous (fun ε : ℝ => sheetScaledKernel profile ε p) := by
    unfold sheetScaledKernel
    fun_prop
  have hzero : sheetScaledKernel profile 0 p =
      Real.exp (-(p.1 ^ 2) / 2) *
        Real.exp (-(p.2 ^ 2 * (profile.g p.1 ^ 2 + 1)) / 2) := by
    simp [sheetScaledKernel]
  rw [← hzero]
  exact hcont.continuousAt.tendsto.mono_left inf_le_left

def sheetScaledWindow (ε : ℝ) : Set (ℝ × ℝ) :=
  {p | |ε * p.2| < 1 / 2}

def sheetScaledDensity (profile : PeriodicSimpleRootProfile)
    (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  (sheetScaledWindow ε).indicator (sheetScaledKernel profile ε) p

theorem sheetScaledWindow_eventually (p : ℝ × ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), p ∈ sheetScaledWindow ε := by
  have hcont : ContinuousAt (fun ε : ℝ => ε * p.2) 0 := by fun_prop
  have hopen : IsOpen {x : ℝ | |x| < 1 / 2} :=
    isOpen_lt continuous_abs continuous_const
  have h : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), |ε * p.2| < 1 / 2 :=
    hcont.eventually (hopen.mem_nhds (by norm_num))
  exact h.filter_mono inf_le_left

theorem sheetScaledDensity_tendsto (profile : PeriodicSimpleRootProfile)
    (p : ℝ × ℝ) :
    Tendsto (fun ε : ℝ => sheetScaledDensity profile ε p)
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.exp (-(p.1 ^ 2) / 2) *
        Real.exp (-(p.2 ^ 2 * (profile.g p.1 ^ 2 + 1)) / 2))) := by
  have hfun : (fun ε : ℝ => sheetScaledDensity profile ε p) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε => sheetScaledKernel profile ε p) := by
    filter_upwards [sheetScaledWindow_eventually p] with ε hε
    simp [sheetScaledDensity, Set.indicator_of_mem hε]
  exact (sheetScaledKernel_tendsto profile p).congr' hfun.symm

theorem integrable_sheet_gaussian_majorant :
    Integrable (fun p : ℝ × ℝ =>
      Real.exp (-(p.1 ^ 2) / 2) * Real.exp (-(p.2 ^ 2) / 8)) volume := by
  have h := integrable_twoNormalGaussianProfile (b₁ := (1 / 2 : ℝ))
    (b₂ := (1 / 8 : ℝ)) (by norm_num) (by norm_num)
  convert h using 1
  funext p
  unfold twoNormalGaussianProfile
  congr 1 <;> ring_nf

/-- Dominated convergence for the actual sheet profile kernel, before the
physical Jacobian and global partition are assembled. -/
theorem sheetScaledDensity_integral_tendsto (profile : PeriodicSimpleRootProfile) :
    Tendsto (fun ε : ℝ =>
      ∫ p : ℝ × ℝ, sheetScaledDensity profile ε p ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ,
        Real.exp (-(p.1 ^ 2) / 2) *
          Real.exp (-(p.2 ^ 2 * (profile.g p.1 ^ 2 + 1)) / 2) ∂volume)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun p : ℝ × ℝ => Real.exp (-(p.1 ^ 2) / 2) * Real.exp (-(p.2 ^ 2) / 8))
  · filter_upwards with ε
    have hcontinuous : Continuous (sheetScaledKernel profile ε) := by
      unfold sheetScaledKernel
      have hg : Continuous profile.g := profile.contDiff_three.continuous
      fun_prop
    have hset : MeasurableSet (sheetScaledWindow ε) := by
      unfold sheetScaledWindow
      exact measurableSet_lt (by fun_prop : Measurable fun p : ℝ × ℝ => |ε * p.2|)
        measurable_const
    exact hcontinuous.aestronglyMeasurable.indicator hset
  · filter_upwards with ε
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · by_cases hp : p ∈ sheetScaledWindow ε
      · simpa [sheetScaledDensity, Set.indicator_of_mem hp] using
          sheetScaledKernel_le_gaussian profile (le_of_lt hp)
      · simp [sheetScaledDensity, Set.indicator_of_notMem hp]
        positivity
          
    · unfold sheetScaledDensity sheetScaledKernel
      by_cases hp : p ∈ sheetScaledWindow ε
      · rw [Set.indicator_of_mem hp]
        exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
      · simp [Set.indicator_of_notMem hp]
  · exact integrable_sheet_gaussian_majorant
  · exact Filter.Eventually.of_forall fun p => sheetScaledDensity_tendsto profile p

end
end VPSP.N2ProfileClassFGeometry20260927

#print axioms VPSP.N2ProfileClassFGeometry20260927.exists_uniform_periodic_root_coercivity
#print axioms VPSP.N2ProfileClassFGeometry20260927.exists_uniform_rescaled_likelihood_envelope
#print axioms VPSP.N2ProfileClassFGeometry20260927.sheetScaledKernel_le_gaussian
#print axioms VPSP.N2ProfileClassFGeometry20260927.sheetScaledDensity_integral_tendsto
