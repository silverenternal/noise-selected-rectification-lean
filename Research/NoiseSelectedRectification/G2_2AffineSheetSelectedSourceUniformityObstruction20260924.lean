import Research.NoiseSelectedRectification.G2_2AffineSheetCanonicalUniformityQuantifierObstruction20260924

/-!
# Exact selected-source obstruction for affine canonical nonescape

A uniform affine reciprocal-grid certificate forces one fixed positive ball
into every actual strict-IFT selected source.  The public strict-IFT source
contract only gives an open neighbourhood at each centre.  This file extracts
the former statement from the actual canonical predicate and proves, with a
shrinking-ball countermodel, that the latter contract does not imply it.
-/

namespace VPSP.G2_2AffineSheetSelectedSourceUniformityObstruction20260924

open Set Metric
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P2NSRSCleanStratumCompatibility VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCanonicalGridCOV

noncomputable section

/-- A uniform reciprocal-grid certificate would in particular put one fixed
positive ball into every *actual* strict-IFT selected source.  This extracts
the precise source-side obligation hidden inside the canonical-cell
predicate; it performs no quantifier exchange. -/
theorem uniform_reciprocalGridCertificate_implies_uniform_selectedSource_ball
    (n : ℕ)
    (hgrid : ∀ q : affineSheetPlaneStratum (),
      IsReciprocalGridCanonicalOwnedCOVCell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility () q n) :
    ∀ q : affineSheetPlaneStratum (),
      Metric.ball (q : Plane) (1 / ((n : ℝ) + 1)) ⊆
        (rankSelectedOrthogonalProductChart affineSheetPlaneForward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (q : Plane)).source := by
  intro q
  exact (hgrid q).2.2.1

/-- A source selector made of genuine open centred balls whose radius shrinks
along the noncompact real line. -/
def shrinkingLocalSource (x : ℝ) : Set ℝ :=
  Metric.ball x (1 / (|x| + 1))

/-- The shrinking selector has exactly the pointwise topological contract
exposed by the selected strict-IFT source. -/
theorem shrinkingLocalSource_isLocal :
    ∀ x : ℝ, IsOpen (shrinkingLocalSource x) ∧ x ∈ shrinkingLocalSource x := by
  intro x
  refine ⟨Metric.isOpen_ball, Metric.mem_ball_self ?_⟩
  positivity

/-- Despite its pointwise positive balls, the shrinking selector contains no
centred ball of one fixed positive radius at every centre. -/
theorem shrinkingLocalSource_has_no_uniform_centered_ball :
    ¬ ∃ r : ℝ, 0 < r ∧
      ∀ x : ℝ, Metric.ball x r ⊆ shrinkingLocalSource x := by
  rintro ⟨r, hr, hball⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < r / 2 by positivity)
  let x : ℝ := n
  let y : ℝ := x + r / 2
  have hy : y ∈ Metric.ball x r := by
    rw [Metric.mem_ball, Real.dist_eq]
    dsimp [y]
    rw [add_sub_cancel_left, abs_of_pos (by positivity : 0 < r / 2)]
    linarith
  have hselected := hball x hy
  change dist y x < 1 / (|x| + 1) at hselected
  have hdist : dist y x = r / 2 := by
    rw [Real.dist_eq]
    dsimp [y]
    rw [add_sub_cancel_left, abs_of_pos (by positivity : 0 < r / 2)]
  have hxabs : |x| = (n : ℝ) := by
    dsimp [x]
    exact abs_of_nonneg (Nat.cast_nonneg n)
  rw [hdist, hxabs] at hselected
  exact (not_lt_of_ge hn.le) hselected

/-- Therefore the exact pointwise selected-source ball shape available for
the affine sheet cannot logically supply the common source radius forced by
a uniform reciprocal-grid certificate. -/
theorem pointwise_local_sources_do_not_imply_uniform_centered_ball :
    ∃ source : ℝ → Set ℝ,
      (∀ x, IsOpen (source x) ∧ x ∈ source x) ∧
      ¬ ∃ r : ℝ, 0 < r ∧ ∀ x, Metric.ball x r ⊆ source x :=
  ⟨shrinkingLocalSource, shrinkingLocalSource_isLocal,
    shrinkingLocalSource_has_no_uniform_centered_ball⟩

end
end VPSP.G2_2AffineSheetSelectedSourceUniformityObstruction20260924

#print axioms VPSP.G2_2AffineSheetSelectedSourceUniformityObstruction20260924.uniform_reciprocalGridCertificate_implies_uniform_selectedSource_ball
#print axioms VPSP.G2_2AffineSheetSelectedSourceUniformityObstruction20260924.shrinkingLocalSource_isLocal
#print axioms VPSP.G2_2AffineSheetSelectedSourceUniformityObstruction20260924.shrinkingLocalSource_has_no_uniform_centered_ball
#print axioms VPSP.G2_2AffineSheetSelectedSourceUniformityObstruction20260924.pointwise_local_sources_do_not_imply_uniform_centered_ball
