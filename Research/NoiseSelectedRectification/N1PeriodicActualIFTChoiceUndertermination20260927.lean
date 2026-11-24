import Research.NoiseSelectedRectification.N2PeriodicSelectedStrictIFTSource20260927
import Research.NoiseSelectedRectification.N1PeriodicActualIFTProductTranslation20260927

/-! For the exact periodic strict-IFT data, the admissible-neighborhood
predicate is stable under arbitrary centred shrinking. This exhibits why the
local IFT witness contract alone cannot certify a uniform canonical radius;
it does not claim that Mathlib's fixed `Classical.choose` performs this shrink. -/

namespace VPSP.N1PeriodicActualIFTChoiceUndertermination20260927

open Set Metric
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.N2PeriodicSelectedStrictIFTSource20260927

noncomputable section

private def root (n : ℕ) : Plane :=
  pairToPlane (periodicIsolatedPoint (n : ℤ))

/-- A valid strict-IFT source from Mathlib's actual selected source, further
intersected with a deliberately shrinking geometric ball. -/
def shrunkActualIFTNeighborhood (n : ℕ) : Set Plane :=
  Classical.choose
    (periodicSelectedImplicitData (root n)).hasStrictFDerivAt.approximates_deriv_on_open_nhds ∩
    Metric.ball (root n) (1 / ((n : ℝ) + 1))

theorem shrunkActualIFTNeighborhood_mem (n : ℕ) :
    root n ∈ shrunkActualIFTNeighborhood n := by
  unfold shrunkActualIFTNeighborhood
  exact ⟨(periodic_chosen_approximating_neighborhood_spec (root n)).1,
    Metric.mem_ball_self (by positivity)⟩

theorem shrunkActualIFTNeighborhood_open (n : ℕ) :
    IsOpen (shrunkActualIFTNeighborhood n) := by
  unfold shrunkActualIFTNeighborhood
  exact (periodic_chosen_approximating_neighborhood_spec (root n)).2.inter
    Metric.isOpen_ball

/-- The full, exact `ApproximatesLinearOn` field survives the shrinking,
with the real periodic `ImplicitFunctionData`, its true product map and its
true derivative equivalence. -/
theorem shrunkActualIFTNeighborhood_approximates (n : ℕ) :
    let d := periodicSelectedImplicitData (root n)
    let e := d.leftDeriv.equivProdOfSurjectiveOfIsCompl d.rightDeriv
      d.range_leftDeriv d.range_rightDeriv d.isCompl_ker
    ApproximatesLinearOn d.prodFun (e : Plane →L[ℝ] _)
      (shrunkActualIFTNeighborhood n) (‖e.symm.toContinuousLinearMap‖₊⁻¹ / 2) := by
  dsimp only
  exact ApproximatesLinearOn.mono_set
    (show shrunkActualIFTNeighborhood n ⊆ Classical.choose
      (periodicSelectedImplicitData (root n)).hasStrictFDerivAt.approximates_deriv_on_open_nhds
      from Set.inter_subset_left)
    (Classical.choose_spec
      (periodicSelectedImplicitData (root n)).hasStrictFDerivAt.approximates_deriv_on_open_nhds).2.2

/-- Despite being valid strict-IFT neighbourhoods for the *actual periodic
implicit-function data*, these admissible choices have no common inner-ball
radius. Thus the IFT witness specification itself is quantitatively too weak;
this is not a statement about the fixed original `Classical.choose` family. -/
theorem shrunkActualIFTNeighborhood_has_no_uniform_ball
    (r : ℝ) (hr : 0 < r) :
    ∃ n : ℕ, ¬ Metric.ball (root n) r ⊆
      shrunkActualIFTNeighborhood n := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt
    (show 0 < r / 4 by positivity)
  let x : Plane := pairToPlane ((n : ℝ) + r / 4, 1)
  have hsub : x - root n = pairToPlane (r / 4, 0) := by
    calc
      x - root n = pairToPlaneLinear ((n : ℝ) + r / 4, 1) -
          pairToPlaneLinear (periodicIsolatedPoint (n : ℤ)) := by
            simp [x, root, pairToPlaneLinear_apply]
      _ = pairToPlaneLinear (r / 4, 0) := by
        rw [← map_sub]
        congr 1
        ext <;> simp [periodicIsolatedPoint]
      _ = pairToPlane (r / 4, 0) := by rw [pairToPlaneLinear_apply]
  have hxball : x ∈ Metric.ball (root n) r := by
    change dist x (root n) < r
    rw [dist_eq_norm, hsub]
    have hnorm := norm_pairToPlane_le_sqrt_two_prod_norm (r / 4, 0)
    have hprod : ‖(r / 4, (0 : ℝ))‖ = r / 4 := by
      simp [Prod.norm_def, abs_of_pos hr, (show 0 ≤ r / 4 by positivity)]
    rw [hprod] at hnorm
    have hsqrt : Real.sqrt 2 ≤ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), Real.sqrt_nonneg 2]
    nlinarith
  refine ⟨n, ?_⟩
  intro hsubset
  have hmem := hsubset hxball
  have hsmall : dist x (root n) < 1 / ((n : ℝ) + 1) :=
    Metric.mem_ball.mp hmem.2
  have hcoord := abs_planeToPair_fst_le_norm (x - root n)
  have hpair : (planeToPair (x - root n)).1 = r / 4 := by
    rw [hsub, planeToPair_pairToPlane]
  rw [hpair, abs_of_pos (by positivity : 0 < r / 4)] at hcoord
  have hlow : r / 4 < 1 / ((n : ℝ) + 1) :=
    hcoord.trans_lt (by simpa [dist_eq_norm] using hsmall)
  exact (not_lt_of_ge hn.le) hlow

#print axioms shrunkActualIFTNeighborhood_approximates
#print axioms shrunkActualIFTNeighborhood_has_no_uniform_ball

end
end VPSP.N1PeriodicActualIFTChoiceUndertermination20260927
