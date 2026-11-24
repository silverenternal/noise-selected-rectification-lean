import Research.NoiseSelectedRectification.R7TargetTaggedSquareBranchMass20260923

/-!
# R7 tagged-coordinate measure exhaustion

For a fixed Borel normal window, this atom defines the actual tagged-coordinate
measures obtained by mapping the increasing strictly-positive square annuli.
It proves their monotonicity and identifies their directed supremum with the
pushforward of the entire finite-window target density.  The zero `x` fibre is
removed only after its literal product-density nullity has been proved.
No probability, posterior convergence, or total-variation statement occurs.
-/
namespace VPSP.R7TaggedMeasureExhaustion20260923

open Filter MeasureTheory Set Topology
open VPSP.R7FiniteJointWeightedTaggedSquareTransport20260923
open VPSP.R7FiniteTargetTaggedSquareBranches20260923
open VPSP.R7PhysicalRawSquareBranchInterchange20260923
open VPSP.R7TargetBindDensityBridge20260923
open VPSP.R7TargetSquareAnnulusExhaustion20260923
open VPSP.R7TargetTaggedSquareBranchMass20260923
open VPSP.R7FiniteProductZeroFibreNullity20260923
noncomputable section

abbrev targetMeasure (L beta : ℝ) (J : Set ℝ) : Measure (ℝ × ℝ) :=
  r7TargetJointMeasure L beta J

/-- The genuine pushed-forward tagged measure on the `n`th positive square
annulus. -/
noncomputable def r7TaggedAnnulusMeasure (L beta : ℝ) (J : Set ℝ) (n : ℕ) :
    Measure ((ℝ × ℝ) × ℝ) :=
  Measure.map squareSignJointMap
    ((targetMeasure L beta J).restrict (r7TargetSquareAnnulusNat n))

/-- The limiting tagged measure is a concrete pushforward, not a notation for
an unproved coordinate law. -/
noncomputable def r7TaggedTargetMeasure (L beta : ℝ) (J : Set ℝ) :
    Measure ((ℝ × ℝ) × ℝ) :=
  Measure.map squareSignJointMap (targetMeasure L beta J)

lemma monotone_r7TaggedAnnulusMeasure (L beta : ℝ) (J : Set ℝ) :
    Monotone (r7TaggedAnnulusMeasure L beta J) := by
  intro m n hmn
  unfold r7TaggedAnnulusMeasure
  exact Measure.map_mono
    (Measure.restrict_mono (monotone_r7TargetSquareAnnulusNat hmn) le_rfl)
    measurable_squareSignJointMap

/-- The finite tagged annulus is exactly the sum of the certified positive and
negative tagged branch images. -/
theorem r7TaggedAnnulusMeasure_eq_twoTaggedBranches
    (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J) (n : ℕ) :
    r7TaggedAnnulusMeasure L beta J n =
      Measure.map tagPosJointMap
        (r7TargetSquareCoordinateBranch L beta J
          (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) +
      Measure.map tagNegJointMap
        (r7TargetSquareCoordinateBranch L beta J
          (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) := by
  let a : ℝ := 1 / ((n : ℝ) + 1)
  let b : ℝ := (n : ℝ) + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a ≤ b := by
    dsimp [a, b]
    have hb : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      have hn : 0 ≤ (n : ℝ) := by exact_mod_cast Nat.zero_le n
      linarith
    calc
      1 / ((n : ℝ) + 1) ≤ 1 := by simpa [one_div] using inv_le_one_of_one_le₀ hb
      _ ≤ (n : ℝ) + 1 := hb
  have hrestrict :
      (targetMeasure L beta J).restrict (r7TargetSquareAnnulusNat n) =
        r7TargetPositiveSquareBranch L beta J a b +
          r7TargetNegativeSquareBranch L beta J a b := by
    rw [r7TargetSquareAnnulusNat_eq_twoBranches]
    rw [Measure.restrict_union
      (VPSP.R7FiniteThreePieceTaggedSquareReassembly20260923.disjoint_r7PositiveSquareBranchSet_r7NegativeSquareBranchSet a b)
      (measurableSet_r7NegativeSquareBranchSet a b)]
    congr 1
    · simpa only [targetMeasure, r7TargetJointMeasure] using
        (r7TargetPositiveSquareBranch_eq_restrict_targetDensity L beta J a b).symm
    · simpa only [targetMeasure, r7TargetJointMeasure] using
        (r7TargetNegativeSquareBranch_eq_restrict_targetDensity L beta J a b).symm
  unfold r7TaggedAnnulusMeasure
  rw [hrestrict, Measure.map_add _ _ measurable_squareSignJointMap,
    map_r7TargetPositiveSquareBranch_Icc L beta J hJ a b ha hab,
    map_r7TargetNegativeSquareBranch_Icc L beta J hJ a b ha hab]

/-- The source target measure gives zero mass to the exceptional fibre. -/
lemma targetMeasure_zeroXFibre (L beta : ℝ) (J : Set ℝ) :
    targetMeasure L beta J zeroXFibre = 0 := by
  unfold targetMeasure r7TargetJointMeasure
  exact withDensity_volume_prod_zeroXFibre volume (r7TargetJointDensity L beta J)

/-- The target density restricted to the union of all permitted annuli is the
entire target density measure. -/
theorem targetMeasure_restrict_iUnion_annuli_eq
    (L beta : ℝ) (J : Set ℝ) :
    (targetMeasure L beta J).restrict (⋃ n : ℕ, r7TargetSquareAnnulusNat n) =
      targetMeasure L beta J := by
  rw [iUnion_r7TargetSquareAnnulusNat]
  apply Measure.restrict_eq_self_of_ae_mem
  have hmem : ∀ᵐ z ∂targetMeasure L beta J, z ∈ zeroXFibreᶜ := by
    rw [ae_iff]
    simpa using targetMeasure_zeroXFibre L beta J
  exact hmem

/-- On each Borel tagged-coordinate event, the concrete annular measures
increase to the concrete full tagged target measure.  This is a genuine
setwise measure exhaustion, while deliberately making no TV claim. -/
theorem tendsto_r7TaggedAnnulusMeasure_apply
    (L beta : ℝ) (J : Set ℝ) (s : Set ((ℝ × ℝ) × ℝ)) (hs : MeasurableSet s) :
    Tendsto (fun n : ℕ => r7TaggedAnnulusMeasure L beta J n s) atTop
      (𝓝 (r7TaggedTargetMeasure L beta J s)) := by
  let f : (ℝ × ℝ) → ((ℝ × ℝ) × ℝ) := squareSignJointMap
  have hmono : Monotone (fun n : ℕ => f ⁻¹' s ∩ r7TargetSquareAnnulusNat n) := by
    intro m n hmn
    exact inter_subset_inter_right _ (monotone_r7TargetSquareAnnulusNat hmn)
  have hlim := MeasureTheory.tendsto_measure_iUnion_atTop
    (μ := targetMeasure L beta J) hmono
  have hunion : ⋃ n : ℕ, f ⁻¹' s ∩ r7TargetSquareAnnulusNat n =
      f ⁻¹' s ∩ zeroXFibreᶜ := by
    rw [← Set.inter_iUnion, iUnion_r7TargetSquareAnnulusNat]
  rw [hunion] at hlim
  have hfull : (targetMeasure L beta J) (f ⁻¹' s ∩ zeroXFibreᶜ) =
      (targetMeasure L beta J) (f ⁻¹' s) := by
    have hr := congrArg (fun μ : Measure (ℝ × ℝ) => μ (f ⁻¹' s))
      (targetMeasure_restrict_iUnion_annuli_eq L beta J)
    rw [Measure.restrict_apply (hs.preimage measurable_squareSignJointMap),
      iUnion_r7TargetSquareAnnulusNat] at hr
    simpa [f] using hr
  rw [hfull] at hlim
  change Tendsto (fun n : ℕ => (targetMeasure L beta J)
    (f ⁻¹' s ∩ r7TargetSquareAnnulusNat n)) atTop
    (𝓝 ((targetMeasure L beta J) (f ⁻¹' s))) at hlim
  simp only [r7TaggedAnnulusMeasure, r7TaggedTargetMeasure,
    Measure.map_apply measurable_squareSignJointMap hs,
    Measure.restrict_apply (hs.preimage measurable_squareSignJointMap)]
  simpa [f] using hlim

end
end VPSP.R7TaggedMeasureExhaustion20260923

#print axioms VPSP.R7TaggedMeasureExhaustion20260923.monotone_r7TaggedAnnulusMeasure
#print axioms VPSP.R7TaggedMeasureExhaustion20260923.r7TaggedAnnulusMeasure_eq_twoTaggedBranches
#print axioms VPSP.R7TaggedMeasureExhaustion20260923.tendsto_r7TaggedAnnulusMeasure_apply
