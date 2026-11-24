import Research.NoiseSelectedRectification.R7PhysicalRawSquareBranchInterchange20260923
import Research.NoiseSelectedRectification.R7TargetSquareAnnulusExhaustion20260923
import Research.NoiseSelectedRectification.R7FiniteThreePieceTaggedSquareReassembly20260923

/-!
# R7 finite tagged-square branch mass and exhaustion

This atom records the finite mass of each *tagged* square-coordinate image and
identifies the sum of their masses with the corresponding strictly positive
square annulus of the literal target density.  Passing to increasing annuli
then exhausts only that finite-window raw target mass.  It contains no
probability, posterior, tail-rate, or total-variation assertion.
-/
namespace VPSP.R7TargetTaggedSquareBranchMass20260923

open Filter MeasureTheory Set
open scoped Topology
open VPSP.R7FiniteJointWeightedTaggedSquareTransport20260923
open VPSP.R7FiniteTargetTaggedSquareBranches20260923
open VPSP.R7PhysicalRawSquareBranchInterchange20260923
open VPSP.R7TargetBindDensityBridge20260923
open VPSP.R7TargetSquareAnnulusExhaustion20260923
noncomputable section

private abbrev targetMeasure (L beta : ℝ) (J : Set ℝ) : Measure (ℝ × ℝ) :=
  (volume.prod volume).withDensity (r7TargetJointDensity L beta J)

lemma r7TargetSquareAnnulusNat_eq_twoBranches (n : ℕ) :
    r7TargetSquareAnnulusNat n =
      r7PositiveSquareBranchSet (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) ∪
        r7NegativeSquareBranchSet (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) := by
  ext z
  rcases z with ⟨x, u⟩
  simp only [r7TargetSquareAnnulusNat, r7PositiveSquareBranchSet,
    r7NegativeSquareBranchSet, Set.mem_prod, Set.mem_univ, and_true,
    Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc, Set.mem_Ioi,
    Set.mem_Iio, Set.mem_union]
  constructor
  · rintro ⟨hl, hu⟩
    have hxne : x ≠ 0 := by
      intro hx
      simp [VPSP.R7FinitePositiveBranchMap20260923.squareMap, hx] at hl
      have hnpos : 0 < (n : ℝ) + 1 := by
        have hn : 0 ≤ (n : ℝ) := by exact_mod_cast Nat.zero_le n
        linarith
      exact (not_le_of_gt hnpos) hl
    rcases lt_or_gt_of_ne hxne with hx | hx
    · exact Or.inr ⟨hx, hl, hu⟩
    · exact Or.inl ⟨hx, hl, hu⟩
  · rintro (⟨_, hl, hu⟩ | ⟨_, hl, hu⟩)
    · exact ⟨hl, hu⟩
    · exact ⟨hl, hu⟩

/-- A tagged positive finite square-coordinate branch is finite. -/
theorem map_tagPos_r7TargetSquareCoordinateBranch_isFinite
    (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    IsFiniteMeasure
      (Measure.map tagPosJointMap (r7TargetSquareCoordinateBranch L beta J a b)) := by
  rw [← map_r7TargetPositiveSquareBranch_Icc L beta J hJ a b ha hab]
  letI : IsFiniteMeasure (r7TargetPositiveSquareBranch L beta J a b) :=
    r7TargetPositiveSquareBranch_isFinite L beta J hJ a b
  exact Measure.isFiniteMeasure_map _ _

/-- A tagged negative finite square-coordinate branch is finite. -/
theorem map_tagNeg_r7TargetSquareCoordinateBranch_isFinite
    (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    IsFiniteMeasure
      (Measure.map tagNegJointMap (r7TargetSquareCoordinateBranch L beta J a b)) := by
  rw [← map_r7TargetNegativeSquareBranch_Icc L beta J hJ a b ha hab]
  letI : IsFiniteMeasure (r7TargetNegativeSquareBranch L beta J a b) :=
    r7TargetNegativeSquareBranch_isFinite L beta J hJ a b
  exact Measure.isFiniteMeasure_map _ _

/-- On every strictly positive finite square window, the total mass of the two
sign-tagged coordinate images is exactly the raw target-density mass in that
annulus. -/
theorem taggedSquareBranch_mass_eq_targetSquareAnnulus_mass
    (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J) (n : ℕ) :
    (Measure.map tagPosJointMap
      (r7TargetSquareCoordinateBranch L beta J (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) Set.univ) +
      (Measure.map tagNegJointMap
        (r7TargetSquareCoordinateBranch L beta J (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) Set.univ) =
      ((targetMeasure L beta J).restrict (r7TargetSquareAnnulusNat n)) Set.univ := by
  let a : ℝ := 1 / ((n : ℝ) + 1)
  let b : ℝ := (n : ℝ) + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a ≤ b := by
    dsimp [a, b]
    have hb : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      have hn : 0 ≤ (n : ℝ) := by exact_mod_cast Nat.zero_le n
      linarith
    calc
      1 / ((n : ℝ) + 1) ≤ 1 := by
        simpa [one_div] using inv_le_one_of_one_le₀ hb
      _ ≤ (n : ℝ) + 1 := hb
  have hmap := map_r7TargetTwoSquareBranches_Icc L beta J hJ a b ha hab
  have hmass := congrArg (fun μ : Measure ((ℝ × ℝ) × ℝ) => μ Set.univ) hmap
  have hrestrict :
      (targetMeasure L beta J).restrict
        (r7PositiveSquareBranchSet a b ∪ r7NegativeSquareBranchSet a b) =
        r7TargetPositiveSquareBranch L beta J a b +
          r7TargetNegativeSquareBranch L beta J a b := by
    rw [Measure.restrict_union
      (VPSP.R7FiniteThreePieceTaggedSquareReassembly20260923.disjoint_r7PositiveSquareBranchSet_r7NegativeSquareBranchSet a b)
      (measurableSet_r7NegativeSquareBranchSet a b),
      ← r7TargetPositiveSquareBranch_eq_restrict_targetDensity L beta J a b,
      ← r7TargetNegativeSquareBranch_eq_restrict_targetDensity L beta J a b]
  change _ = ((targetMeasure L beta J).restrict (r7TargetSquareAnnulusNat n)) Set.univ
  rw [r7TargetSquareAnnulusNat_eq_twoBranches]
  rw [hrestrict]
  simpa only [Measure.add_apply, Measure.map_apply measurable_squareSignJointMap
    MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ,
    Measure.map_apply measurable_tagPosJointMap MeasurableSet.univ,
    Measure.map_apply measurable_tagNegJointMap MeasurableSet.univ,
    Set.preimage_univ] using hmass.symm

/-- The masses of the two finite tagged images, taken on the canonical
increasing positive square annuli, converge to the total finite-window raw
target mass. -/
theorem tendsto_taggedSquareBranch_mass
    (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J) :
    Tendsto
      (fun n : ℕ =>
        (Measure.map tagPosJointMap
          (r7TargetSquareCoordinateBranch L beta J
            (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) Set.univ) +
          (Measure.map tagNegJointMap
            (r7TargetSquareCoordinateBranch L beta J
              (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) Set.univ))
      atTop
      (𝓝 ((targetMeasure L beta J) Set.univ)) := by
  change Tendsto
      (fun n : ℕ =>
        (Measure.map tagPosJointMap
          (r7TargetSquareCoordinateBranch L beta J
            (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) Set.univ) +
          (Measure.map tagNegJointMap
            (r7TargetSquareCoordinateBranch L beta J
              (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) Set.univ))
      atTop
      (𝓝 ((r7TargetJointMeasure L beta J) Set.univ))
  apply (tendsto_congr' (Filter.Eventually.of_forall fun n =>
    taggedSquareBranch_mass_eq_targetSquareAnnulus_mass L beta J hJ n)).mpr
    (tendsto_r7TargetJointMeasure_squareAnnulus_mass L beta J hJ)

end
end VPSP.R7TargetTaggedSquareBranchMass20260923

#print axioms VPSP.R7TargetTaggedSquareBranchMass20260923.map_tagPos_r7TargetSquareCoordinateBranch_isFinite
#print axioms VPSP.R7TargetTaggedSquareBranchMass20260923.map_tagNeg_r7TargetSquareCoordinateBranch_isFinite
#print axioms VPSP.R7TargetTaggedSquareBranchMass20260923.tendsto_taggedSquareBranch_mass
