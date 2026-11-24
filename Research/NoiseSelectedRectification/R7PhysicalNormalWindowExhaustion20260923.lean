import Research.NoiseSelectedRectification.R7PhysicalSourceBindBridge20260923

/-!
# R7 physical normal-window exhaustion

The literal scalar physical raw law is finite.  Its restrictions to the
increasing Borel normal-coordinate windows `[-n,n]` exhaust its total raw
mass.  This is a measure-mass statement only: it neither identifies the
full target pushforward nor normalizes a coordinate law.
-/
namespace VPSP.R7PhysicalNormalWindowExhaustion20260923
open Filter MeasureTheory Set Topology
open VPSP.R7PhysicalSourceBindBridge20260923
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7SkewBindConditionalTransport20260923
open VPSP.R7LogTailScalarGaussianNormalizer
open VPSP.R7PhysicalNormalizerPhaseBridge20260918
noncomputable section

/-- The literal normal-coordinate window of radius `n`. -/
def r7NormalWindowNat (L beta : ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  r7SourceNormalWindow L beta (Icc (-(n : ℝ)) n)

lemma measurableSet_r7NormalWindowNat (L beta : ℝ) (n : ℕ) :
    MeasurableSet (r7NormalWindowNat L beta n) := by
  unfold r7NormalWindowNat r7SourceNormalWindow
  exact (measurableSet_Icc.preimage (measurable_r7NormalScale L beta))

lemma monotone_r7NormalWindowNat (L beta : ℝ) :
    Monotone (r7NormalWindowNat L beta) := by
  intro m n hmn z hz
  unfold r7NormalWindowNat r7SourceNormalWindow at hz ⊢
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  exact ⟨(neg_le_neg hmn').trans hz.1, hz.2.trans hmn'⟩

lemma iUnion_r7NormalWindowNat (L beta : ℝ) :
    ⋃ n : ℕ, r7NormalWindowNat L beta n = Set.univ := by
  apply eq_univ_of_forall
  intro z
  rcases exists_nat_ge |r7NormalScale L beta z.1 z.2| with ⟨n, hn⟩
  apply Set.mem_iUnion.mpr
  refine ⟨n, ?_⟩
  unfold r7NormalWindowNat r7SourceNormalWindow
  exact ⟨(neg_le_neg hn).trans (neg_abs_le _), (le_abs_self _).trans hn⟩

/-- Finite Borel normal-coordinate windows exhaust the mass of the literal
unnormalised physical R7 law. -/
theorem tendsto_r7PhysicalRaw_normalWindow_mass (L beta : ℝ) :
    Tendsto
      (fun n : ℕ =>
        ((scalarPhysicalRawMeasure L beta).restrict (r7NormalWindowNat L beta n)) Set.univ)
      atTop
      (𝓝 ((scalarPhysicalRawMeasure L beta) Set.univ)) := by
  letI : IsFiniteMeasure (scalarPhysicalRawMeasure L beta) :=
    scalarPhysicalRawMeasure_isFinite L beta
  have hlim := MeasureTheory.tendsto_measure_iUnion_atTop
    (μ := scalarPhysicalRawMeasure L beta) (monotone_r7NormalWindowNat L beta)
  rw [iUnion_r7NormalWindowNat L beta] at hlim
  change Tendsto (fun n : ℕ => (scalarPhysicalRawMeasure L beta) (r7NormalWindowNat L beta n))
    atTop (𝓝 ((scalarPhysicalRawMeasure L beta) Set.univ)) at hlim
  simpa only [Measure.restrict_apply_univ] using hlim

/-- The same exhaustion converges to the strictly positive physical iterated
normalizer, after identifying raw mass with its checked density integral. -/
theorem tendsto_r7PhysicalRaw_normalWindow_mass_to_integral_normalizer
    (L beta : ℝ) :
    Tendsto
      (fun n : ℕ =>
        ((scalarPhysicalRawMeasure L beta).restrict (r7NormalWindowNat L beta n)) Set.univ)
      atTop
      (𝓝 (ENNReal.ofReal (scalarPhysicalIteratedNormalizer L beta))) := by
  have hmass : (scalarPhysicalRawMeasure L beta) Set.univ =
      ENNReal.ofReal (scalarPhysicalIteratedNormalizer L beta) := by
    unfold scalarPhysicalRawMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_scalarPhysicalRawDensity L beta)
      (ae_of_all _ fun z => (scalarPhysicalRawDensity_pos L beta z).le)]
    exact congrArg ENNReal.ofReal (integral_scalarPhysicalRawDensity_eq_iterated L beta)
  simpa only [hmass] using tendsto_r7PhysicalRaw_normalWindow_mass L beta

end
end VPSP.R7PhysicalNormalWindowExhaustion20260923

#print axioms VPSP.R7PhysicalNormalWindowExhaustion20260923.tendsto_r7PhysicalRaw_normalWindow_mass
#print axioms VPSP.R7PhysicalNormalWindowExhaustion20260923.tendsto_r7PhysicalRaw_normalWindow_mass_to_integral_normalizer
