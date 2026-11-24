import Research.NoiseSelectedRectification.N2PeriodicCanonicalNonescapeProducer20260927
import Research.NoiseSelectedRectification.P2NSRSPeriodicIsolatedPlaneAffineConjugacy

/-! Literal two-periodic F-side symmetry, and the strict-IFT source field of
the actual complete reciprocal-grid canonical certificate. -/

namespace VPSP.N2PeriodicFullCertificateEquivariance20260927

open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSCanonicalCellCover
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSLocalCOVCell
open VPSP.P1CleanStratumLocalGeometry

noncomputable section

/-- The full nonlinear periodic forward map is invariant under integer
multiples of a two-unit horizontal translation. -/
theorem periodicMixedForward_two_shift (k : ℤ) (s y : ℝ) :
    periodicMixedForward (s + 2 * (k : ℝ), y) = periodicMixedForward (s, y) := by
  have hphase : Real.pi * (s + 2 * (k : ℝ)) =
      Real.pi * s + (k : ℝ) * (2 * Real.pi) := by ring
  apply Prod.ext
  · change y * Real.sin (Real.pi * (s + 2 * (k : ℝ))) =
      y * Real.sin (Real.pi * s)
    rw [hphase, Real.sin_add_int_mul_two_pi]
  · rfl

/-- The actual Fréchet derivative field has the same two-unit symmetry. -/
theorem periodicMixedForwardDerivative_two_shift (k : ℤ) (s y : ℝ) :
    periodicMixedForwardDerivative (s + 2 * (k : ℝ), y) =
      periodicMixedForwardDerivative (s, y) := by
  have hphase : Real.pi * (s + 2 * (k : ℝ)) =
      Real.pi * s + (k : ℝ) * (2 * Real.pi) := by ring
  simp only [periodicMixedForwardDerivative, hphase,
    Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

/-- The source translation in the actual Euclidean plane. -/
def periodicPlaneTwoShift (k : ℤ) (x : Plane) : Plane :=
  pairToPlane ((planeToPair x).1 + 2 * (k : ℝ), (planeToPair x).2)

theorem periodicPlaneForward_two_shift (k : ℤ) (x : Plane) :
    periodicPlaneForward (periodicPlaneTwoShift k x) = periodicPlaneForward x := by
  unfold periodicPlaneForward periodicPlaneTwoShift
  rw [planeToPair_pairToPlane, periodicMixedForward_two_shift]

theorem fderiv_periodicPlaneForward_two_shift (k : ℤ) (x : Plane) :
    fderiv ℝ periodicPlaneForward (periodicPlaneTwoShift k x) =
      fderiv ℝ periodicPlaneForward x := by
  rw [fderiv_periodicPlaneForward, fderiv_periodicPlaneForward]
  simp only [periodicPlaneTwoShift, planeToPair_pairToPlane,
    periodicMixedForwardDerivative_two_shift]

/-- The true residual energy is invariant under the same translation. -/
theorem periodicMixedEnergy_two_shift (k : ℤ) (s y : ℝ) :
    periodicMixedEnergy (s + 2 * (k : ℝ), y) = periodicMixedEnergy (s, y) := by
  simp only [periodicMixedEnergy, periodicMixedForward_two_shift]

/-- The complete selected canonical certificate contains a specific strict
IFT source-ball condition. This field is the first transport obligation,
independently of F's formula-level periodicity. -/
theorem periodic_sheet_grid_certificate_forces_selected_ift_source_ball
    (N : ℕ) (s : ℝ)
    (hcert : IsReciprocalGridCanonicalOwnedCOVCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility (Sum.inl ())
      ⟨pairToPlane (s, 0), by
        change (planeToPair (pairToPlane (s, 0))).2 = 0
        simp [planeToPair_pairToPlane]⟩ N) :
    Metric.ball (pairToPlane (s, 0)) (1 / ((N : ℝ) + 1)) ⊆
      (rankSelectedOrthogonalProductChart periodicPlaneForward
        (periodicNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (pairToPlane (s, 0))).source := by
  exact hcert.2.2.1

/-- The corresponding unavoidable source field at each isolated root. Even
the checked affine F conjugacy and inverse germ transport do not supply one
index N here until their neighborhoods share a uniform selected-source ball. -/
theorem periodic_isolated_grid_certificate_forces_selected_ift_source_ball
    (N : ℕ) (n : ℤ)
    (hcert : IsReciprocalGridCanonicalOwnedCOVCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility (Sum.inr n)
      ⟨pairToPlane (periodicIsolatedPoint n), by rfl⟩ N) :
    Metric.ball (pairToPlane (periodicIsolatedPoint n))
      (1 / ((N : ℝ) + 1)) ⊆
      (rankSelectedOrthogonalProductChart periodicPlaneForward
        (periodicNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (pairToPlane (periodicIsolatedPoint n))).source := by
  exact hcert.2.2.1

/-- A family of local source balls centred at translated copies of one
periodic point. The coordinate formula may remain the identity on every
ball, yet the selected domain sizes shrink. -/
def shrinkingPeriodicSource (n : ℕ) : Set ℝ :=
  Metric.ball (2 * (n : ℝ)) (1 / ((n : ℝ) + 1))

theorem shrinkingPeriodicSource_open (n : ℕ) :
    IsOpen (shrinkingPeriodicSource n) := Metric.isOpen_ball

theorem shrinkingPeriodicSource_contains_centre (n : ℕ) :
    2 * (n : ℝ) ∈ shrinkingPeriodicSource n := by
  exact Metric.mem_ball_self (by positivity)

/-- No positive radius fits into every selected translated source, despite
each source being open and containing its corresponding translated centre.
This is a logical countermodel to extracting a uniform radius from pointwise
strict-IFT source membership plus formula periodicity. It is not a claim
about the literal canonical strict-IFT source. -/
theorem shrinkingPeriodicSource_has_no_uniform_radius
    (r : ℝ) (hr : 0 < r) :
    ∃ n : ℕ, ¬ Metric.ball (2 * (n : ℝ)) r ⊆ shrinkingPeriodicSource n := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by positivity : 0 < r / 2)
  refine ⟨n, ?_⟩
  intro hsubset
  let p : ℝ := 2 * (n : ℝ) + r / 2
  have hp : p ∈ Metric.ball (2 * (n : ℝ)) r := by
    change dist p (2 * (n : ℝ)) < r
    dsimp [p]
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity : 0 < r / 2)]
    linarith
  have hp_source := hsubset hp
  change dist p (2 * (n : ℝ)) < 1 / ((n : ℝ) + 1) at hp_source
  dsimp [p] at hp_source
  rw [Real.dist_eq, add_sub_cancel_left,
    abs_of_pos (by positivity : 0 < r / 2)] at hp_source
  exact (not_lt_of_ge hn.le) hp_source

end
end VPSP.N2PeriodicFullCertificateEquivariance20260927

#print axioms VPSP.N2PeriodicFullCertificateEquivariance20260927.periodicMixedForward_two_shift
#print axioms VPSP.N2PeriodicFullCertificateEquivariance20260927.periodicMixedForwardDerivative_two_shift
#print axioms VPSP.N2PeriodicFullCertificateEquivariance20260927.periodicPlaneForward_two_shift
#print axioms VPSP.N2PeriodicFullCertificateEquivariance20260927.fderiv_periodicPlaneForward_two_shift
#print axioms VPSP.N2PeriodicFullCertificateEquivariance20260927.periodicMixedEnergy_two_shift
#print axioms VPSP.N2PeriodicFullCertificateEquivariance20260927.periodic_sheet_grid_certificate_forces_selected_ift_source_ball
#print axioms VPSP.N2PeriodicFullCertificateEquivariance20260927.periodic_isolated_grid_certificate_forces_selected_ift_source_ball
#print axioms VPSP.N2PeriodicFullCertificateEquivariance20260927.shrinkingPeriodicSource_open
#print axioms VPSP.N2PeriodicFullCertificateEquivariance20260927.shrinkingPeriodicSource_contains_centre
#print axioms VPSP.N2PeriodicFullCertificateEquivariance20260927.shrinkingPeriodicSource_has_no_uniform_radius
