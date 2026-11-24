import Research.NoiseSelectedRectification.N1PeriodicActualIFTProductTranslation20260927
import Research.NoiseSelectedRectification.N2PeriodicSelectedStrictIFTSource20260927

/-! A single actual strict-IFT approximation neighborhood generates a
uniform *alternative* witness along its full translation orbit.  The
construction does not identify these translates with independently selected
`Classical.choose` neighborhoods. -/

namespace VPSP.N1PeriodicActualIFTOrbitWitness20260927

open Set Metric
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.N2PeriodicFullCertificateEquivariance20260927
open VPSP.N1PeriodicActualIFTProductTranslation20260927
open VPSP.N2PeriodicSelectedStrictIFTSource20260927
open VPSP.P1OrthogonalSubmersionProductChart

noncomputable section

set_option maxHeartbeats 1000000

/-- Two-shifts have their expected inverse on the actual Euclidean plane. -/
theorem periodicPlaneTwoShift_neg_cancel (k : ℤ) (x : Plane) :
    periodicPlaneTwoShift k (periodicPlaneTwoShift (-k) x) = x := by
  rw [periodicPlaneTwoShift_eq_add, periodicPlaneTwoShift_eq_add]
  simp only [Int.cast_neg, mul_neg]
  rw [← pairToPlaneLinear_apply, ← pairToPlaneLinear_apply]
  have hneg : pairToPlaneLinear (-(2 * (k : ℝ)), 0) =
      -pairToPlaneLinear (2 * (k : ℝ), 0) := by
    rw [← map_neg]
    congr 1
    ext <;> simp
  rw [hneg]
  abel

/-- Every translated ball is exactly the image of the original ball. -/
theorem periodicPlaneTwoShift_ball (k : ℤ) (base : Plane) (r : ℝ) :
    periodicPlaneTwoShift k '' Metric.ball base r =
      Metric.ball (periodicPlaneTwoShift k base) r := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hd : dist (periodicPlaneTwoShift k x) (periodicPlaneTwoShift k base) =
        dist x base := by
      rw [dist_eq_norm, dist_eq_norm, periodicPlaneTwoShift_sub]
    simpa only [Metric.mem_ball, hd] using hx
  · intro hz
    refine ⟨periodicPlaneTwoShift (-k) z, ?_, periodicPlaneTwoShift_neg_cancel k z⟩
    have hd : dist (periodicPlaneTwoShift (-k) z) base =
        dist z (periodicPlaneTwoShift k base) := by
      have h := periodicPlaneTwoShift_sub (-k) z (periodicPlaneTwoShift k base)
      have hcancel : periodicPlaneTwoShift (-k) (periodicPlaneTwoShift k base) = base := by
        simpa only [neg_neg] using periodicPlaneTwoShift_neg_cancel (-k) base
      rw [hcancel] at h
      simpa only [dist_eq_norm] using congrArg norm h
    simpa only [Metric.mem_ball, hd] using hz

/-- The two blocks of the derivative-frozen orthogonal product coordinate
are literally translation invariant. This is a formula-level result for the
actual periodic map, before selecting any inverse-function neighborhood. -/
theorem actual_orthogonal_product_coordinate_two_shift
    (k : ℤ) (base z : Plane) :
    (periodicPlaneForward (periodicPlaneTwoShift k z),
      orthogonalKernelCoordinate (fderiv ℝ periodicPlaneForward base)
        (periodicPlaneTwoShift k z - periodicPlaneTwoShift k base)) =
    (periodicPlaneForward z,
      orthogonalKernelCoordinate (fderiv ℝ periodicPlaneForward base) (z - base)) := by
  rw [periodicPlaneForward_two_shift, periodicPlaneTwoShift_sub]

/-- One actual approximation witness gives a fixed approximation constant
and a fixed inner ball at every integer translate of its base.  The source
here is explicitly transported; it is not Mathlib's selected source at the
translated point. -/
theorem actual_forward_has_uniform_translated_approximation_orbit
    (base : Plane) (s : Set Plane) (c : NNReal)
    (hbase : base ∈ s) (hopen : IsOpen s)
    (happrox : ApproximatesLinearOn periodicPlaneForward
      (fderiv ℝ periodicPlaneForward base) s c) :
    ∃ r : ℝ, 0 < r ∧ ∀ k : ℤ,
      Metric.ball (periodicPlaneTwoShift k base) r ⊆
          periodicPlaneTwoShift k '' s ∧
      ApproximatesLinearOn periodicPlaneForward
        (fderiv ℝ periodicPlaneForward (periodicPlaneTwoShift k base))
        (periodicPlaneTwoShift k '' s) c := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen base hbase
  refine ⟨r, hr, ?_⟩
  intro k
  constructor
  · rw [← periodicPlaneTwoShift_ball k base r]
    exact Set.image_mono hball
  · exact forward_approximatesLinearOn_two_shift k base s c happrox

/-- A precise sufficient bridge from the analytic orbit transport to the
*literal* independently chosen strict-IFT sources. The hypothesis is exactly
the selected-source inclusion which is presently unavailable. -/
theorem selected_source_orbit_inclusion_gives_uniform_radius
    (base : Plane)
    (htransport : ∀ k : ℤ,
      periodicPlaneTwoShift k ''
          Classical.choose
            (periodicSelectedImplicitData base).hasStrictFDerivAt.approximates_deriv_on_open_nhds ⊆
        Classical.choose
          (periodicSelectedImplicitData (periodicPlaneTwoShift k base)).hasStrictFDerivAt.approximates_deriv_on_open_nhds) :
    ∃ r : ℝ, 0 < r ∧ ∀ k : ℤ,
      Metric.ball (periodicPlaneTwoShift k base) r ⊆
        Classical.choose
          (periodicSelectedImplicitData (periodicPlaneTwoShift k base)).hasStrictFDerivAt.approximates_deriv_on_open_nhds := by
  obtain ⟨r, hr, hball⟩ :=
    periodic_chosen_approximating_neighborhood_pointwise_ball base
  refine ⟨r, hr, ?_⟩
  intro k
  rw [← periodicPlaneTwoShift_ball k base r]
  exact (Set.image_mono hball).trans (htransport k)

end
end VPSP.N1PeriodicActualIFTOrbitWitness20260927

#print axioms VPSP.N1PeriodicActualIFTOrbitWitness20260927.periodicPlaneTwoShift_neg_cancel
#print axioms VPSP.N1PeriodicActualIFTOrbitWitness20260927.periodicPlaneTwoShift_ball
#print axioms VPSP.N1PeriodicActualIFTOrbitWitness20260927.actual_orthogonal_product_coordinate_two_shift
#print axioms VPSP.N1PeriodicActualIFTOrbitWitness20260927.actual_forward_has_uniform_translated_approximation_orbit
#print axioms VPSP.N1PeriodicActualIFTOrbitWitness20260927.selected_source_orbit_inclusion_gives_uniform_radius
