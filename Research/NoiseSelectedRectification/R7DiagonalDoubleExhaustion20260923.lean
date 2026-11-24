import Research.NoiseSelectedRectification.R7NormalWindowTargetMassLimit20260923
import Research.NoiseSelectedRectification.R7TaggedMeasureExhaustion20260923

/-!
# R7 diagonal normal/square exhaustion

This atom studies the concrete diagonal truncations that simultaneously impose
`u ∈ [-n,n]` and the strictly positive square annulus indexed by `n`.  It
proves their tagged-coordinate masses exhaust the full raw tagged target
measure.  The result is setwise (on Borel tagged events) and mass convergence;
it does not assert total variation convergence.
-/
namespace VPSP.R7DiagonalDoubleExhaustion20260923

open Filter MeasureTheory Set Topology
open VPSP.R7NormalWindowTargetMassLimit20260923
open VPSP.R7TaggedMeasureExhaustion20260923
open VPSP.R7TargetSquareAnnulusExhaustion20260923
open VPSP.R7TargetBindDensityBridge20260923
open VPSP.R7SkewBindConditionalTransport20260923
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7FiniteJointWeightedTaggedSquareTransport20260923
noncomputable section

/-- The full unwindowed literal target density measure. -/
abbrev r7FullTargetMeasure (L beta : ℝ) : Measure (ℝ × ℝ) :=
  r7TargetJointMeasure L beta Set.univ

/-- The `n`th concrete diagonal target restriction. -/
noncomputable def r7DiagonalTargetMeasure (L beta : ℝ) (n : ℕ) : Measure (ℝ × ℝ) :=
  (r7TargetNormalWindowNatMeasure L beta n).restrict (r7TargetSquareAnnulusNat n)

/-- The tagged-coordinate image of the diagonal restriction. -/
noncomputable def r7DiagonalTaggedMeasure (L beta : ℝ) (n : ℕ) :
    Measure ((ℝ × ℝ) × ℝ) :=
  Measure.map squareSignJointMap (r7DiagonalTargetMeasure L beta n)

/-- The genuine full raw tagged target measure. -/
noncomputable def r7FullTaggedTargetMeasure (L beta : ℝ) : Measure ((ℝ × ℝ) × ℝ) :=
  Measure.map squareSignJointMap (r7FullTargetMeasure L beta)

private def normalTargetWindowNat (n : ℕ) : Set (ℝ × ℝ) :=
  Set.univ ×ˢ Icc (-(n : ℝ)) n

private lemma measurableSet_normalTargetWindowNat (n : ℕ) :
    MeasurableSet (normalTargetWindowNat n) :=
  MeasurableSet.univ.prod measurableSet_Icc

/-- A finite normal target window is literally a restriction of the full
unwindowed target density. -/
private theorem r7TargetNormalWindowNatMeasure_eq_full_restrict (L beta : ℝ) (n : ℕ) :
    r7TargetNormalWindowNatMeasure L beta n =
      (r7FullTargetMeasure L beta).restrict (normalTargetWindowNat n) := by
  unfold r7TargetNormalWindowNatMeasure r7FullTargetMeasure r7TargetJointMeasure
  rw [restrict_withDensity (measurableSet_normalTargetWindowNat n), ← withDensity_indicator
    (measurableSet_normalTargetWindowNat n)]
  congr 1
  funext z
  rcases z with ⟨x, u⟩
  by_cases hu : u ∈ Icc (-(n : ℝ)) n <;>
    simp [r7TargetJointDensity, r7TargetDensity, normalTargetWindowNat, hu]


/-- The simultaneous normal/square diagonal window. -/
private def r7DiagonalWindowNat (n : ℕ) : Set (ℝ × ℝ) :=
  r7TargetSquareAnnulusNat n ∩ normalTargetWindowNat n

private lemma measurableSet_r7DiagonalWindowNat (n : ℕ) :
    MeasurableSet (r7DiagonalWindowNat n) :=
  (measurableSet_r7TargetSquareAnnulusNat n).inter
    (measurableSet_normalTargetWindowNat n)

private lemma monotone_normalTargetWindowNat : Monotone normalTargetWindowNat := by
  intro m n hmn z hz
  rcases hz with ⟨-, hu⟩
  have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  exact ⟨Set.mem_univ _, ⟨(neg_le_neg hmn').trans hu.1, hu.2.trans hmn'⟩⟩

private lemma iUnion_normalTargetWindowNat :
    ⋃ n : ℕ, normalTargetWindowNat n = Set.univ := by
  apply eq_univ_of_forall
  rintro ⟨x, u⟩
  obtain ⟨n, hn⟩ := exists_nat_ge |u|
  refine Set.mem_iUnion.mpr ⟨n, Set.mem_prod.mpr ⟨Set.mem_univ _, ?_⟩⟩
  rw [mem_Icc]
  have hn' : |u| ≤ (n : ℝ) := by exact_mod_cast hn
  exact ⟨(neg_le_neg hn').trans (neg_abs_le u),
    (le_abs_self u).trans hn'⟩

private lemma monotone_r7DiagonalWindowNat : Monotone r7DiagonalWindowNat := by
  intro m n hmn z hz
  exact ⟨monotone_r7TargetSquareAnnulusNat hmn hz.1,
    monotone_normalTargetWindowNat hmn hz.2⟩

/-- Diagonal windows exhaust all normal coordinates and every nonzero square
coordinate.  The only omitted fibre is `x = 0`. -/
private lemma iUnion_r7DiagonalWindowNat :
    ⋃ n : ℕ, r7DiagonalWindowNat n = VPSP.R7FiniteProductZeroFibreNullity20260923.zeroXFibreᶜ := by
  ext z
  constructor
  · intro hz
    rcases Set.mem_iUnion.mp hz with ⟨k, hk⟩
    have hann : z ∈ ⋃ k : ℕ, r7TargetSquareAnnulusNat k :=
      Set.mem_iUnion.mpr ⟨k, hk.1⟩
    simpa [iUnion_r7TargetSquareAnnulusNat] using hann
  · intro hz
    have hann : z ∈ ⋃ n : ℕ, r7TargetSquareAnnulusNat n := by
      simpa [iUnion_r7TargetSquareAnnulusNat] using hz
    have hnormal : z ∈ ⋃ n : ℕ, normalTargetWindowNat n := by
      simpa [iUnion_normalTargetWindowNat]
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hann
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hnormal
    refine Set.mem_iUnion.mpr ⟨max a b, ?_⟩
    exact ⟨monotone_r7TargetSquareAnnulusNat (le_max_left _ _) ha,
      monotone_normalTargetWindowNat (le_max_right _ _) hb⟩

private theorem r7DiagonalTargetMeasure_eq_full_restrict (L beta : ℝ) (n : ℕ) :
    r7DiagonalTargetMeasure L beta n =
      (r7FullTargetMeasure L beta).restrict (r7DiagonalWindowNat n) := by
  unfold r7DiagonalTargetMeasure r7DiagonalWindowNat
  rw [r7TargetNormalWindowNatMeasure_eq_full_restrict L beta n,
    Measure.restrict_restrict (measurableSet_r7TargetSquareAnnulusNat n)]

/-- The full target density gives the omitted `x = 0` fibre zero mass. -/
private lemma r7FullTargetMeasure_VPSP.R7FiniteProductZeroFibreNullity20260923.zeroXFibre (L beta : ℝ) :
    r7FullTargetMeasure L beta VPSP.R7FiniteProductZeroFibreNullity20260923.zeroXFibre = 0 := by
  exact targetMeasure_zeroXFibre L beta Set.univ

/-- On every Borel tagged event, concrete diagonal truncations increase to the
full raw tagged target measure.  This is a setwise exhaustion only. -/
theorem tendsto_r7DiagonalTaggedMeasure_apply
    (L beta : ℝ) (s : Set ((ℝ × ℝ) × ℝ)) (hs : MeasurableSet s) :
    Tendsto (fun n : ℕ => r7DiagonalTaggedMeasure L beta n s) atTop
      (𝓝 (r7FullTaggedTargetMeasure L beta s)) := by
  let f : (ℝ × ℝ) → ((ℝ × ℝ) × ℝ) := squareSignJointMap
  have hmono : Monotone (fun n : ℕ => f ⁻¹' s ∩ r7DiagonalWindowNat n) := by
    intro m n hmn
    exact inter_subset_inter_right _ (monotone_r7DiagonalWindowNat hmn)
  have hlim := MeasureTheory.tendsto_measure_iUnion_atTop
    (μ := r7FullTargetMeasure L beta) hmono
  have hunion : ⋃ n : ℕ, f ⁻¹' s ∩ r7DiagonalWindowNat n =
      f ⁻¹' s ∩ VPSP.R7FiniteProductZeroFibreNullity20260923.zeroXFibreᶜ := by
    rw [← Set.inter_iUnion, iUnion_r7DiagonalWindowNat]
  rw [hunion] at hlim
  have hfull : (r7FullTargetMeasure L beta) (f ⁻¹' s ∩ VPSP.R7FiniteProductZeroFibreNullity20260923.zeroXFibreᶜ) =
      (r7FullTargetMeasure L beta) (f ⁻¹' s) := by
    have hrestrict : (r7FullTargetMeasure L beta).restrict VPSP.R7FiniteProductZeroFibreNullity20260923.zeroXFibreᶜ =
        r7FullTargetMeasure L beta := by
      apply Measure.restrict_eq_self_of_ae_mem
      rw [ae_iff]
      simpa using r7FullTargetMeasure_VPSP.R7FiniteProductZeroFibreNullity20260923.zeroXFibre L beta
    have hr := congrArg (fun μ : Measure (ℝ × ℝ) => μ (f ⁻¹' s)) hrestrict
    rw [Measure.restrict_apply (hs.preimage measurable_squareSignJointMap)] at hr
    simpa [f] using hr
  rw [hfull] at hlim
  change Tendsto (fun n : ℕ => (r7FullTargetMeasure L beta)
    (f ⁻¹' s ∩ r7DiagonalWindowNat n)) atTop
    (𝓝 ((r7FullTargetMeasure L beta) (f ⁻¹' s))) at hlim
  simp only [r7DiagonalTaggedMeasure, r7FullTaggedTargetMeasure,
    r7DiagonalTargetMeasure_eq_full_restrict, Measure.map_apply measurable_squareSignJointMap hs,
    Measure.restrict_apply (hs.preimage measurable_squareSignJointMap)]
  simpa [f] using hlim

/-- The diagonal tagged total masses converge to the concrete full tagged raw
mass. -/
theorem tendsto_r7DiagonalTaggedMeasure_mass (L beta : ℝ) :
    Tendsto (fun n : ℕ => r7DiagonalTaggedMeasure L beta n Set.univ) atTop
      (𝓝 (r7FullTaggedTargetMeasure L beta Set.univ)) := by
  simpa using tendsto_r7DiagonalTaggedMeasure_apply L beta Set.univ MeasurableSet.univ

/-- The full tagged raw mass is exactly the physical raw normalizer. -/
theorem r7FullTaggedTargetMeasure_univ (L beta : ℝ) :
    r7FullTaggedTargetMeasure L beta Set.univ =
      (scalarPhysicalRawMeasure L beta) Set.univ := by
  unfold r7FullTaggedTargetMeasure r7FullTargetMeasure r7TargetJointMeasure
  rw [Measure.map_apply measurable_squareSignJointMap MeasurableSet.univ]
  simp only [Set.preimage_univ]
  rw [← VPSP.R7FiniteTargetTaggedSquareBranches20260923.map_r7RawNormalWindow_eq_targetJointDensity
    L beta Set.univ MeasurableSet.univ]
  have hmeas : Measurable (fun p : ℝ × ℝ =>
      (p.1, r7NormalScale L beta p.1 p.2)) :=
    measurable_fst.prodMk (measurable_r7NormalScale L beta)
  rw [Measure.map_apply hmeas MeasurableSet.univ]
  simp [VPSP.R7PhysicalSourceBindBridge20260923.r7SourceNormalWindow]

/-- The diagonal tagged total masses therefore converge to the actual physical
raw normalizer. -/
theorem tendsto_r7DiagonalTaggedMeasure_mass_to_physicalRaw (L beta : ℝ) :
    Tendsto (fun n : ℕ => r7DiagonalTaggedMeasure L beta n Set.univ) atTop
      (𝓝 ((scalarPhysicalRawMeasure L beta) Set.univ)) := by
  rw [← r7FullTaggedTargetMeasure_univ L beta]
  exact tendsto_r7DiagonalTaggedMeasure_mass L beta

end
end VPSP.R7DiagonalDoubleExhaustion20260923

#print axioms VPSP.R7DiagonalDoubleExhaustion20260923.tendsto_r7DiagonalTaggedMeasure_apply
#print axioms VPSP.R7DiagonalDoubleExhaustion20260923.tendsto_r7DiagonalTaggedMeasure_mass
#print axioms VPSP.R7DiagonalDoubleExhaustion20260923.r7FullTaggedTargetMeasure_univ
#print axioms VPSP.R7DiagonalDoubleExhaustion20260923.tendsto_r7DiagonalTaggedMeasure_mass_to_physicalRaw
