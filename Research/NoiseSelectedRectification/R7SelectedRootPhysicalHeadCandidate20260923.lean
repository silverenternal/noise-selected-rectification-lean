import Research.NoiseSelectedRectification.R7NormalizedFiniteWindowTransport20260923

/-!
# Selected-root physical heads and separately normalized candidates

This atom names the literal physical head used by a future critical-root
truncation.  It makes no assertion identifying its omitted physical mass with
the equation-(49) tail: that bridge needs the two-branch square Jacobian.
-/

namespace VPSP.R7SelectedRootPhysicalHeadCandidate20260923

open MeasureTheory Set
open scoped ENNReal
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7NormalizedFiniteWindowTransport20260923

noncomputable section

/-- The physical selected-root head: the strictly positive square coordinate
is retained through the cutoff `T n`. -/
def r7SelectedRootPhysicalHead (T : ℕ → ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ^ 2 ∧ z.1 ^ 2 ≤ T n}

/-- The raw density cut down to the selected-root physical head. -/
def r7SelectedRootPhysicalHeadDensity (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (z : ℝ × ℝ) : ℝ :=
  by
    classical
    exact if z ∈ r7SelectedRootPhysicalHead T n then scalarPhysicalRawDensity L beta z else 0

/-- The corresponding literal raw physical head measure. -/
def r7SelectedRootPhysicalRawHeadMeasure (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    Measure (ℝ × ℝ) :=
  (scalarPhysicalRawMeasure L beta).restrict (r7SelectedRootPhysicalHead T n)

/-- Its mass before head-specific normalization. -/
def r7SelectedRootPhysicalRawHeadMass (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) : ENNReal :=
  scalarPhysicalRawMeasure L beta (r7SelectedRootPhysicalHead T n)

/-- The candidate law normalizes the head by its own mass.  It is deliberately
not normalized by the global physical normalizer. -/
def r7SelectedRootPhysicalCandidateMeasure (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    Measure (ℝ × ℝ) :=
  (r7SelectedRootPhysicalRawHeadMass L beta T n)⁻¹ •
    r7SelectedRootPhysicalRawHeadMeasure L beta T n

lemma measurableSet_r7SelectedRootPhysicalHead (T : ℕ → ℝ) (n : ℕ) :
    MeasurableSet (r7SelectedRootPhysicalHead T n) := by
  unfold r7SelectedRootPhysicalHead
  exact (measurableSet_lt measurable_const (measurable_fst.pow_const (2 : ℕ))).inter
    (measurableSet_le (measurable_fst.pow_const (2 : ℕ)) measurable_const)

lemma measurable_r7SelectedRootPhysicalHeadDensity (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    Measurable (r7SelectedRootPhysicalHeadDensity L beta T n) := by
  unfold r7SelectedRootPhysicalHeadDensity
  exact (measurable_scalarPhysicalRawDensity L beta).ite
    (measurableSet_r7SelectedRootPhysicalHead T n) measurable_const

theorem r7SelectedRootPhysicalRawHeadMeasure_eq_withDensity
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    r7SelectedRootPhysicalRawHeadMeasure L beta T n =
      scalarPhysicalReferenceMeasure.withDensity
        (fun z => ENNReal.ofReal (r7SelectedRootPhysicalHeadDensity L beta T n z)) := by
  rw [r7SelectedRootPhysicalRawHeadMeasure, scalarPhysicalRawMeasure,
    restrict_withDensity (measurableSet_r7SelectedRootPhysicalHead T n),
    ← withDensity_indicator (measurableSet_r7SelectedRootPhysicalHead T n)]
  congr 1
  funext z
  classical
  by_cases hz : z ∈ r7SelectedRootPhysicalHead T n <;> simp [r7SelectedRootPhysicalHeadDensity, hz]

lemma r7SelectedRootPhysicalRawHeadMeasure_univ (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    r7SelectedRootPhysicalRawHeadMeasure L beta T n Set.univ =
      r7SelectedRootPhysicalRawHeadMass L beta T n := by
  simp only [r7SelectedRootPhysicalRawHeadMeasure, r7SelectedRootPhysicalRawHeadMass,
    Measure.restrict_apply_univ]

lemma r7SelectedRootPhysicalRawHeadMass_lt_top (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    r7SelectedRootPhysicalRawHeadMass L beta T n < ∞ := by
  unfold r7SelectedRootPhysicalRawHeadMass
  exact lt_of_le_of_lt (measure_mono (subset_univ _))
    (scalarPhysicalRawMeasure_isFinite L beta).measure_univ_lt_top

lemma r7SelectedRootPhysicalRawHeadMeasure_isFinite (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    IsFiniteMeasure (r7SelectedRootPhysicalRawHeadMeasure L beta T n) := by
  refine ⟨?_⟩
  rw [r7SelectedRootPhysicalRawHeadMeasure_univ]
  exact r7SelectedRootPhysicalRawHeadMass_lt_top L beta T n

/-- The separately normalized head is a probability measure as soon as its
literal raw mass is positive. -/
theorem r7SelectedRootPhysicalCandidateMeasure_univ
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (hmass : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n) :
    r7SelectedRootPhysicalCandidateMeasure L beta T n Set.univ = 1 := by
  rw [r7SelectedRootPhysicalCandidateMeasure, Measure.smul_apply,
    r7SelectedRootPhysicalRawHeadMeasure_univ]
  exact ENNReal.inv_mul_cancel (ne_of_gt hmass)
    (ne_of_lt (r7SelectedRootPhysicalRawHeadMass_lt_top L beta T n))

/-- The global posterior restricted to the head still uses the global scale.
This is the exact algebraic distinction from the separately normalized
candidate above. -/
theorem scalarPhysicalPosteriorMeasure_restrict_selectedRootHead
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    (scalarPhysicalPosteriorMeasure L beta).restrict (r7SelectedRootPhysicalHead T n) =
      r7PhysicalNormalizerInv L beta • r7SelectedRootPhysicalRawHeadMeasure L beta T n := by
  rw [scalarPhysicalPosteriorMeasure_eq_normalizerInv_smul_raw,
    Measure.restrict_smul]
  rfl

/-- Hence the global posterior head mass is the raw head mass multiplied by
one fixed global reciprocal normalizer. -/
theorem scalarPhysicalPosteriorMeasure_selectedRootHead_mass
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    scalarPhysicalPosteriorMeasure L beta (r7SelectedRootPhysicalHead T n) =
      r7PhysicalNormalizerInv L beta • r7SelectedRootPhysicalRawHeadMass L beta T n := by
  have h := congrArg (fun μ : Measure (ℝ × ℝ) => μ Set.univ)
    (scalarPhysicalPosteriorMeasure_restrict_selectedRootHead L beta T n)
  simpa only [Measure.restrict_apply_univ, Measure.smul_apply,
    r7SelectedRootPhysicalRawHeadMeasure_univ] using h

end
end VPSP.R7SelectedRootPhysicalHeadCandidate20260923

#print axioms VPSP.R7SelectedRootPhysicalHeadCandidate20260923.measurableSet_r7SelectedRootPhysicalHead
#print axioms VPSP.R7SelectedRootPhysicalHeadCandidate20260923.measurable_r7SelectedRootPhysicalHeadDensity
#print axioms VPSP.R7SelectedRootPhysicalHeadCandidate20260923.r7SelectedRootPhysicalRawHeadMeasure_eq_withDensity
#print axioms VPSP.R7SelectedRootPhysicalHeadCandidate20260923.r7SelectedRootPhysicalRawHeadMass_lt_top
#print axioms VPSP.R7SelectedRootPhysicalHeadCandidate20260923.r7SelectedRootPhysicalCandidateMeasure_univ
#print axioms VPSP.R7SelectedRootPhysicalHeadCandidate20260923.scalarPhysicalPosteriorMeasure_selectedRootHead_mass
