import Research.NoiseSelectedRectification.R7FiniteProductZeroFibreNullity20260923
import Research.NoiseSelectedRectification.R7FiniteTargetTaggedSquareBranches20260923

/-!
# R7 target square-window mass exhaustion

The finite-window target joint density arising from the physical raw normal
skew map has finite mass. Its restrictions to increasing square-coordinate
balls exhaust that raw target mass. This is an unnormalised measure statement;
it makes no posterior, total-variation, or tail-rate claim.
-/
namespace VPSP.R7TargetSquareAnnulusExhaustion20260923
open Filter MeasureTheory Set Topology
open VPSP.R7FiniteTargetTaggedSquareBranches20260923
open VPSP.R7FinitePositiveBranchMap20260923
open VPSP.R7FiniteProductZeroFibreNullity20260923
open VPSP.R7TargetBindDensityBridge20260923
open VPSP.R7PhysicalSourceBindBridge20260923
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7SkewBindConditionalTransport20260923
noncomputable section

/-- The literal target joint measure for the Borel normal window `J`. -/
noncomputable def r7TargetJointMeasure (L beta : ℝ) (J : Set ℝ) : Measure (ℝ × ℝ) :=
  (volume.prod volume).withDensity (r7TargetJointDensity L beta J)

/-- A finite square-coordinate ball, retaining every normal target coordinate. -/
def r7TargetSquareWindowNat (n : ℕ) : Set (ℝ × ℝ) :=
  (squareMap ⁻¹' Icc (0 : ℝ) n) ×ˢ Set.univ

lemma measurableSet_r7TargetSquareWindowNat (n : ℕ) :
    MeasurableSet (r7TargetSquareWindowNat n) := by
  unfold r7TargetSquareWindowNat
  exact (measurableSet_Icc.preimage measurable_squareMap).prod MeasurableSet.univ

lemma monotone_r7TargetSquareWindowNat : Monotone r7TargetSquareWindowNat := by
  intro m n hmn z hz
  rcases hz with ⟨hx, hu⟩
  refine ⟨?_, hu⟩
  exact ⟨hx.1, hx.2.trans (by exact_mod_cast hmn)⟩

lemma iUnion_r7TargetSquareWindowNat : ⋃ n : ℕ, r7TargetSquareWindowNat n = Set.univ := by
  apply eq_univ_of_forall
  intro z
  rcases exists_nat_ge (z.1 ^ 2) with ⟨n, hn⟩
  refine Set.mem_iUnion.mpr ⟨n, ?_⟩
  exact ⟨⟨sq_nonneg z.1, hn⟩, Set.mem_univ _⟩


/-- A strictly positive finite square annulus.  These are the windows accepted
by the positive and negative tagged-square branch transports. -/
def r7TargetSquareAnnulusNat (n : ℕ) : Set (ℝ × ℝ) :=
  (squareMap ⁻¹' Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) ×ˢ Set.univ

lemma measurableSet_r7TargetSquareAnnulusNat (n : ℕ) :
    MeasurableSet (r7TargetSquareAnnulusNat n) := by
  unfold r7TargetSquareAnnulusNat
  exact (measurableSet_Icc.preimage measurable_squareMap).prod MeasurableSet.univ

lemma monotone_r7TargetSquareAnnulusNat : Monotone r7TargetSquareAnnulusNat := by
  intro m n hmn z hz
  rcases hz with ⟨hx, hu⟩
  refine ⟨?_, hu⟩
  refine ⟨?_, hx.2.trans (by exact_mod_cast Nat.add_le_add_right hmn 1)⟩
  have hcast : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right hmn 1
  exact one_div_le_one_div_of_le (by positivity) hcast |>.trans hx.1

/-- Strictly positive square annuli exhaust exactly the complement of the
exceptional zero first-coordinate fibre. -/
lemma iUnion_r7TargetSquareAnnulusNat :
    ⋃ n : ℕ, r7TargetSquareAnnulusNat n = zeroXFibreᶜ := by
  ext z
  constructor
  · intro hz
    rcases Set.mem_iUnion.mp hz with ⟨n, hn⟩
    have hn' : 1 / ((n : ℝ) + 1) ≤ squareMap z.1 ∧ squareMap z.1 ≤ (n : ℝ) + 1 := by
      simpa [r7TargetSquareAnnulusNat] using hn
    clear hn
    intro hz0
    have hz1 : z.1 = 0 := by simpa [zeroXFibre] using hz0
    have hpos : 0 < squareMap z.1 := lt_of_lt_of_le (by positivity) hn'.1
    simp [squareMap, hz1] at hpos
  · intro hz
    have hne : z.1 ≠ 0 := by simpa [zeroXFibre] using hz
    have hsqpos : 0 < z.1 ^ 2 := sq_pos_of_ne_zero hne
    rcases exists_nat_ge (max (z.1 ^ 2) (1 / (z.1 ^ 2))) with ⟨n, hn⟩
    refine Set.mem_iUnion.mpr ⟨n, ⟨?_, Set.mem_univ _⟩⟩
    change 1 / ((n : ℝ) + 1) ≤ z.1 ^ 2 ∧ z.1 ^ 2 ≤ (n : ℝ) + 1
    constructor
    · rw [one_div_le (by positivity) hsqpos]
      exact (le_max_right _ _).trans (hn.trans (le_add_of_nonneg_right zero_le_one))
    · exact (le_max_left _ _).trans (hn.trans (le_add_of_nonneg_right zero_le_one))

/-- The target density measure is finite because it is exactly the measurable
normal-skew image of a restriction of the already finite physical raw law. -/
theorem r7TargetJointMeasure_isFinite (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J) :
    IsFiniteMeasure (r7TargetJointMeasure L beta J) := by
  unfold r7TargetJointMeasure
  rw [← map_r7RawNormalWindow_eq_targetJointDensity L beta J hJ]
  letI : IsFiniteMeasure (scalarPhysicalRawMeasure L beta) :=
    scalarPhysicalRawMeasure_isFinite L beta
  infer_instance

/-- Strictly positive finite square annuli also exhaust the target raw mass:
the omitted zero fibre is null for its product-Lebesgue density. -/
theorem tendsto_r7TargetJointMeasure_squareAnnulus_mass
    (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J) :
    Tendsto
      (fun n : ℕ => ((r7TargetJointMeasure L beta J).restrict
        (r7TargetSquareAnnulusNat n)) Set.univ)
      atTop
      (𝓝 ((r7TargetJointMeasure L beta J) Set.univ)) := by
  letI : IsFiniteMeasure (r7TargetJointMeasure L beta J) :=
    r7TargetJointMeasure_isFinite L beta J hJ
  have hzero : (r7TargetJointMeasure L beta J) zeroXFibre = 0 := by
    unfold r7TargetJointMeasure
    exact withDensity_volume_prod_zeroXFibre volume (r7TargetJointDensity L beta J)
  have hcompl : (r7TargetJointMeasure L beta J) zeroXFibreᶜ =
      (r7TargetJointMeasure L beta J) Set.univ := by
    rw [← measure_add_measure_compl measurableSet_zeroXFibre]
    simp [hzero]
  have hlim := MeasureTheory.tendsto_measure_iUnion_atTop
    (μ := r7TargetJointMeasure L beta J) monotone_r7TargetSquareAnnulusNat
  rw [iUnion_r7TargetSquareAnnulusNat, hcompl] at hlim
  change Tendsto (fun n : ℕ => (r7TargetJointMeasure L beta J)
    (r7TargetSquareAnnulusNat n)) atTop
    (𝓝 ((r7TargetJointMeasure L beta J) Set.univ)) at hlim
  simpa only [Measure.restrict_apply_univ] using hlim

/-- The annular mass exhaustion in the exact physical raw normal-skew image
coordinates. -/
theorem tendsto_map_r7PhysicalRaw_normalWindow_squareAnnulus_mass
    (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J) :
    Tendsto
      (fun n : ℕ =>
        ((Measure.map (fun p : ℝ × ℝ =>
          (p.1, r7NormalScale L beta p.1 p.2))
          ((scalarPhysicalRawMeasure L beta).restrict
            (r7SourceNormalWindow L beta J))).restrict
          (r7TargetSquareAnnulusNat n)) Set.univ)
      atTop
      (𝓝 ((Measure.map (fun p : ℝ × ℝ =>
        (p.1, r7NormalScale L beta p.1 p.2))
        ((scalarPhysicalRawMeasure L beta).restrict
          (r7SourceNormalWindow L beta J))) Set.univ)) := by
  rw [map_r7RawNormalWindow_eq_targetJointDensity L beta J hJ]
  exact tendsto_r7TargetJointMeasure_squareAnnulus_mass L beta J hJ

/-- Increasing finite square-coordinate windows exhaust the mass of the exact
finite-window target density. -/
theorem tendsto_r7TargetJointMeasure_squareWindow_mass
    (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J) :
    Tendsto
      (fun n : ℕ => ((r7TargetJointMeasure L beta J).restrict
        (r7TargetSquareWindowNat n)) Set.univ)
      atTop
      (𝓝 ((r7TargetJointMeasure L beta J) Set.univ)) := by
  letI : IsFiniteMeasure (r7TargetJointMeasure L beta J) :=
    r7TargetJointMeasure_isFinite L beta J hJ
  have hlim := MeasureTheory.tendsto_measure_iUnion_atTop
    (μ := r7TargetJointMeasure L beta J) monotone_r7TargetSquareWindowNat
  rw [iUnion_r7TargetSquareWindowNat] at hlim
  change Tendsto (fun n : ℕ => (r7TargetJointMeasure L beta J)
    (r7TargetSquareWindowNat n)) atTop
    (𝓝 ((r7TargetJointMeasure L beta J) Set.univ)) at hlim
  simpa only [Measure.restrict_apply_univ] using hlim

/-- The same target square-window exhaustion stated directly for the physical
raw normal-skew image. -/
theorem tendsto_map_r7PhysicalRaw_normalWindow_squareWindow_mass
    (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J) :
    Tendsto
      (fun n : ℕ =>
        ((Measure.map (fun p : ℝ × ℝ =>
          (p.1, r7NormalScale L beta p.1 p.2))
          ((scalarPhysicalRawMeasure L beta).restrict
            (r7SourceNormalWindow L beta J))).restrict
          (r7TargetSquareWindowNat n)) Set.univ)
      atTop
      (𝓝 ((Measure.map (fun p : ℝ × ℝ =>
        (p.1, r7NormalScale L beta p.1 p.2))
        ((scalarPhysicalRawMeasure L beta).restrict
          (r7SourceNormalWindow L beta J))) Set.univ)) := by
  rw [map_r7RawNormalWindow_eq_targetJointDensity L beta J hJ]
  exact tendsto_r7TargetJointMeasure_squareWindow_mass L beta J hJ

end
end VPSP.R7TargetSquareAnnulusExhaustion20260923

#print axioms VPSP.R7TargetSquareAnnulusExhaustion20260923.r7TargetJointMeasure_isFinite
#print axioms VPSP.R7TargetSquareAnnulusExhaustion20260923.tendsto_r7TargetJointMeasure_squareAnnulus_mass
#print axioms VPSP.R7TargetSquareAnnulusExhaustion20260923.tendsto_r7TargetJointMeasure_squareWindow_mass
