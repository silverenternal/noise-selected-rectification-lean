import Research.NoiseSelectedRectification.N1PeriodicActualIFTOrbitWitness20260927
import Research.NoiseSelectedRectification.P2NSRSPeriodicIsolatedRankSelectedAlgebra
import Research.NoiseSelectedRectification.N2PeriodicExplicitIsolatedCOV20260927

/-! A constructive, orbit-coherent alternative strict approximation source
for the actual periodic forward map at every isolated integer root. It is
built from two fixed base certificates, then translated by true two-periodic
symmetry. It is distinct from independently selected canonical sources. -/
namespace VPSP.N1PeriodicUniformAlternativeForwardIFT20260927

open Set Metric
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.N2PeriodicFullCertificateEquivariance20260927
open VPSP.N1PeriodicActualIFTProductTranslation20260927
open VPSP.N1PeriodicActualIFTOrbitWitness20260927
open VPSP.N2PeriodicExplicitIsolatedCOV20260927

noncomputable section

private theorem base_forward_has_ball_approximation (b : Plane) :
    ∃ r : ℝ, 0 < r ∧
      ApproximatesLinearOn periodicPlaneForward
        (fderiv ℝ periodicPlaneForward b) (Metric.ball b r) (1 / 4) := by
  have hstrict : HasStrictFDerivAt periodicPlaneForward
      (fderiv ℝ periodicPlaneForward b) b :=
    contDiff_periodicPlaneForward.hasStrictFDerivAt (by norm_num)
  obtain ⟨s, hs, happ⟩ :=
    hstrict.approximates_deriv_on_nhds
      (Or.inr (by norm_num : (0 : NNReal) < 1 / 4))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs
  exact ⟨r, hr, happ.mono_set hball⟩

/-- One forward approximation ball at a base transports with exactly the
same positive radius and approximation constant along every two-shift. -/
theorem uniform_forward_approximation_on_two_shift_orbit (b : Plane) :
    ∃ r : ℝ, 0 < r ∧ ∀ k : ℤ,
      ApproximatesLinearOn periodicPlaneForward
        (fderiv ℝ periodicPlaneForward (periodicPlaneTwoShift k b))
        (Metric.ball (periodicPlaneTwoShift k b) r) (1 / 4) := by
  obtain ⟨r, hr, happ⟩ := base_forward_has_ball_approximation b
  refine ⟨r, hr, ?_⟩
  intro k
  rw [← periodicPlaneTwoShift_ball k b r]
  exact forward_approximatesLinearOn_two_shift k b (Metric.ball b r) (1 / 4) happ

private theorem two_shift_zero_root (k : ℤ) :
    periodicPlaneTwoShift k (pairToPlane (periodicIsolatedPoint 0)) =
      pairToPlane (periodicIsolatedPoint (2 * k)) := by
  simp [periodicPlaneTwoShift, periodicIsolatedPoint,
    planeToPair_pairToPlane]

private theorem two_shift_one_root (k : ℤ) :
    periodicPlaneTwoShift k (pairToPlane (periodicIsolatedPoint 1)) =
      pairToPlane (periodicIsolatedPoint (2 * k + 1)) := by
  simp [periodicPlaneTwoShift, periodicIsolatedPoint,
    planeToPair_pairToPlane]
  congr 1
  ext <;> push_cast <;> ring

/-- A single radius works at every isolated root for an explicit coherent
choice of forward-map approximation balls. The forward derivative is full rank at these roots; this theorem records the
uniform approximation field needed for a strict local inverse certificate.
It concerns these balls, not the original `Classical.choose` sources. -/
theorem uniform_forward_approximation_at_all_isolated_roots :
    ∃ r : ℝ, 0 < r ∧ ∀ n : ℤ,
      ApproximatesLinearOn periodicPlaneForward
        (fderiv ℝ periodicPlaneForward
          (pairToPlane (periodicIsolatedPoint n)))
        (Metric.ball (pairToPlane (periodicIsolatedPoint n)) r) (1 / 4) := by
  obtain ⟨r0, hr0, h0⟩ :=
    uniform_forward_approximation_on_two_shift_orbit
      (pairToPlane (periodicIsolatedPoint 0))
  obtain ⟨r1, hr1, h1⟩ :=
    uniform_forward_approximation_on_two_shift_orbit
      (pairToPlane (periodicIsolatedPoint 1))
  refine ⟨min r0 r1, lt_min hr0 hr1, ?_⟩
  intro n
  rcases n.even_or_odd with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h := (h0 k).mono_set (Metric.ball_subset_ball (min_le_left r0 r1))
    simpa only [two_shift_zero_root, two_mul] using h
  · have h := (h1 k).mono_set (Metric.ball_subset_ball (min_le_right r0 r1))
    simpa only [two_shift_one_root, two_mul, add_assoc] using h

/-- A coherent replacement source family with one common radius: every ball
is inside the exact nonlinear isolated COV chart source and supports the
actual forward-map strict-derivative approximation with constant `1/4`.
The source balls here are constructed explicitly and are not the original
least-grid `Classical.choose` source balls. -/
theorem uniform_isolated_replacement_chart_and_forward_approximation :
    ∃ r : ℝ, 0 < r ∧ ∀ n : ℤ,
      (Metric.ball (pairToPlane (periodicIsolatedPoint n)) r ⊆
        planeToPair ⁻¹' isolatedCOVSource) ∧
      ApproximatesLinearOn periodicPlaneForward
        (fderiv ℝ periodicPlaneForward
          (pairToPlane (periodicIsolatedPoint n)))
        (Metric.ball (pairToPlane (periodicIsolatedPoint n)) r) (1 / 4) := by
  obtain ⟨r0, hr0, happ⟩ :=
    uniform_forward_approximation_at_all_isolated_roots
  refine ⟨min r0 (1 / 4), lt_min hr0 (by norm_num), ?_⟩
  intro n
  constructor
  · intro x hx
    have hdist : dist x (pairToPlane (periodicIsolatedPoint n)) < 1 / 4 :=
      (Metric.mem_ball.mp hx).trans_le (min_le_right _ _)
    have hcoord := abs_planeToPair_snd_le_norm
      (x - pairToPlane (periodicIsolatedPoint n))
    have hpair : (planeToPair (x - pairToPlane
        (periodicIsolatedPoint n))).2 = (planeToPair x).2 - 1 := by
      rw [← planeToPairLinear_apply, map_sub]
      simp only [planeToPairLinear_apply, planeToPair_pairToPlane,
        periodicIsolatedPoint, Prod.snd_sub]
    rw [hpair] at hcoord
    have hy : |(planeToPair x).2 - 1| < 1 / 4 :=
      hcoord.trans_lt (by simpa [dist_eq_norm] using hdist)
    have hbounds := abs_lt.mp hy
    exact ⟨by linarith, by linarith⟩
  · exact (happ n).mono_set
      (Metric.ball_subset_ball (min_le_left _ _))

/-- Quantitative uniform local inverse estimate for the constructed
replacement balls: physical displacement is at most four times residual
output displacement, independently of the isolated root index. -/
theorem uniform_isolated_replacement_forward_antilipschitz :
    ∃ r : ℝ, 0 < r ∧ ∀ (n : ℤ) (x y : Plane),
      x ∈ Metric.ball (pairToPlane (periodicIsolatedPoint n)) r →
      y ∈ Metric.ball (pairToPlane (periodicIsolatedPoint n)) r →
      ‖x - y‖ ≤ 4 * ‖periodicPlaneForward x - periodicPlaneForward y‖ := by
  obtain ⟨r, hr, hchart⟩ :=
    uniform_isolated_replacement_chart_and_forward_approximation
  refine ⟨r, hr, ?_⟩
  intro n x y hx hy
  let D := fderiv ℝ periodicPlaneForward
    (pairToPlane (periodicIsolatedPoint n))
  have happrox := (hchart n).2 x hx y hy
  have hD : (Real.sqrt 2)⁻¹ * ‖x - y‖ ≤ ‖D (x - y)‖ := by
    simpa only [D, fderiv_periodicPlaneForward, planeToPair_pairToPlane] using
      inv_sqrt_two_norm_le_periodicPlaneDerivative_at_isolatedPoint n (x - y)
  have htri : ‖D (x - y)‖ ≤
      ‖periodicPlaneForward x - periodicPlaneForward y‖ +
      ‖periodicPlaneForward x - periodicPlaneForward y - D (x - y)‖ := by
    have heq : D (x - y) =
        (periodicPlaneForward x - periodicPlaneForward y) -
          ((periodicPlaneForward x - periodicPlaneForward y) - D (x - y)) := by
      abel
    calc
      ‖D (x - y)‖ = ‖(periodicPlaneForward x - periodicPlaneForward y) -
          ((periodicPlaneForward x - periodicPlaneForward y) - D (x - y))‖ :=
        congrArg norm heq
      _ ≤ _ := norm_sub_le _ _
  have hsqrt : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), Real.sqrt_nonneg 2]
  have hsqrtpos : 0 < Real.sqrt 2 := by positivity
  have hinv : (1 / 2 : ℝ) ≤ (Real.sqrt 2)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hsqrtpos hsqrt
  have hhalf : (1 / 2 : ℝ) * ‖x - y‖ ≤ ‖D (x - y)‖ :=
    (mul_le_mul_of_nonneg_right hinv (norm_nonneg _)).trans hD
  have herror : ‖periodicPlaneForward x - periodicPlaneForward y - D (x - y)‖ ≤
      (1 / 4 : ℝ) * ‖x - y‖ := by
    convert happrox using 1; norm_num
  nlinarith [norm_nonneg (x - y),
    norm_nonneg (periodicPlaneForward x - periodicPlaneForward y)]

/-- The same constructed radius makes the physical nonlinear forward map
injective on every isolated-root replacement ball. -/
theorem uniform_isolated_replacement_forward_injOn :
    ∃ r : ℝ, 0 < r ∧ ∀ n : ℤ,
      Set.InjOn periodicPlaneForward
        (Metric.ball (pairToPlane (periodicIsolatedPoint n)) r) := by
  obtain ⟨r, hr, hanti⟩ :=
    uniform_isolated_replacement_forward_antilipschitz
  refine ⟨r, hr, ?_⟩
  intro n x hx y hy heq
  have h := hanti n x y hx hy
  rw [heq, sub_self, norm_zero, mul_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

#print axioms uniform_forward_approximation_on_two_shift_orbit
#print axioms uniform_forward_approximation_at_all_isolated_roots
#print axioms uniform_isolated_replacement_chart_and_forward_approximation
#print axioms uniform_isolated_replacement_forward_antilipschitz
#print axioms uniform_isolated_replacement_forward_injOn

end
end VPSP.N1PeriodicUniformAlternativeForwardIFT20260927
