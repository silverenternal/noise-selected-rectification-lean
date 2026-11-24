import Research.NoiseSelectedRectification.N3ProfileRootUnionPositiveMass20260927
import Research.NoiseSelectedRectification.N3ProfileAmbientTVBoundary20260927
import Mathlib.Probability.ConditionalProbability

/-! Exact physical total-variation boundary for the rare root-union
conditional law. The existing label-level ℓ¹ convergence is compatible with
maximal separation of the continuous physical law from its atomic limit. -/

namespace VPSP.N3ProfileRootConditionalTVBoundary20260927

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
open VPSP.P1PeriodicCleanFibreClass
open VPSP.N2ProfileRootBoxCountableReassembly20260927
open VPSP.N2ProfileClassIsolatedSeries20260927
open VPSP.N2ProfileClassTwoTermPositivity20260927
open VPSP.N2ProfileClassIsolatedAtoms20260927
open VPSP.N2ProfileClassPhysicalCemetery20260927
open VPSP.N3ProfileRootUnionConditionalAtomicLaw20260927
open VPSP.N3ProfileTangentialPhysicalAtomlessness20260927
open VPSP.N3ProfileRootUnionPositiveMass20260927
open VPSP.N3ProfileAmbientTVBoundary20260927

noncomputable section

def physicalRootUnion (profile : PeriodicSimpleRootProfile) (ρ : ℝ) :
    Set (ℝ × ℝ) :=
  ⋃ i : RootLabel profile, rootBoxFamily profile ρ i

def rootConditionalPhysicalMeasure (profile : PeriodicSimpleRootProfile)
    (ρ ε : ℝ) : Measure (ℝ × ℝ) :=
  ProbabilityTheory.cond (profilePhysicalPosteriorMeasure profile ε)
    (physicalRootUnion profile ρ)

instance rootConditionalPhysicalMeasure_finite
    (profile : PeriodicSimpleRootProfile) (ρ ε : ℝ) :
    IsFiniteMeasure (rootConditionalPhysicalMeasure profile ρ ε) := by
  unfold rootConditionalPhysicalMeasure
  infer_instance

def physicalRootAtomicLimit (profile : PeriodicSimpleRootProfile) :
    Measure (ℝ × ℝ) :=
  Measure.sum fun i : RootLabel profile =>
    ENNReal.ofReal (rootAtomicWeight profile i) •
      Measure.dirac (profile.periodicRootPoint i.1.1 i.2, (1 : ℝ))

def rootPlane : Set (ℝ × ℝ) := Set.univ ×ˢ ({1} : Set ℝ)

theorem rootPlane_measurable : MeasurableSet rootPlane := by
  unfold rootPlane
  exact MeasurableSet.univ.prod (measurableSet_singleton 1)

theorem volume_rootPlane : (volume : Measure (ℝ × ℝ)) rootPlane = 0 := by
  rw [rootPlane, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod]
  simp

theorem rootConditionalPhysicalMeasure_rootPlane_zero
    (profile : PeriodicSimpleRootProfile) (ρ ε : ℝ) :
    rootConditionalPhysicalMeasure profile ρ ε rootPlane = 0 := by
  have hnull : profilePhysicalPosteriorMeasure profile ε rootPlane = 0 :=
    (withDensity_absolutelyContinuous (volume : Measure (ℝ × ℝ)) _)
      volume_rootPlane
  exact (ProbabilityTheory.cond_absolutelyContinuous (s := physicalRootUnion profile ρ))
    hnull

theorem physicalRootAtomicLimit_rootPlane
    (profile : PeriodicSimpleRootProfile) :
    physicalRootAtomicLimit profile rootPlane = 1 := by
  rw [physicalRootAtomicLimit, Measure.sum_apply _ rootPlane_measurable]
  have hterm : (fun i : RootLabel profile =>
      (ENNReal.ofReal (rootAtomicWeight profile i) •
        Measure.dirac (profile.periodicRootPoint i.1.1 i.2, (1 : ℝ))) rootPlane) =
      fun i => ENNReal.ofReal (rootAtomicWeight profile i) := by
    funext i
    rw [Measure.smul_apply, Measure.dirac_apply_of_mem (by simp [rootPlane])]
    simp
  rw [hterm]
  have hsum : Summable (fun i : RootLabel profile => rootAtomicWeight profile i) := by
    unfold rootAtomicWeight
    exact (summable_isolatedCellCoefficient profile).div_const _
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun i => (rootAtomicWeight_pos profile i).le) hsum,
    rootAtomicWeight_tsum_eq_one]
  norm_num

theorem physicalRootAtomicLimit_univ
    (profile : PeriodicSimpleRootProfile) :
    physicalRootAtomicLimit profile Set.univ = 1 := by
  rw [physicalRootAtomicLimit, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one]
  have hsum : Summable (fun i : RootLabel profile => rootAtomicWeight profile i) := by
    unfold rootAtomicWeight
    exact (summable_isolatedCellCoefficient profile).div_const _
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun i => (rootAtomicWeight_pos profile i).le) hsum,
    rootAtomicWeight_tsum_eq_one]
  norm_num

instance physicalRootAtomicLimit_probability (profile : PeriodicSimpleRootProfile) :
    IsProbabilityMeasure (physicalRootAtomicLimit profile) :=
  ⟨physicalRootAtomicLimit_univ profile⟩

theorem physicalRootUnion_open (profile : PeriodicSimpleRootProfile) (ρ : ℝ) :
    IsOpen (physicalRootUnion profile ρ) := by
  unfold physicalRootUnion
  apply isOpen_iUnion
  intro i
  dsimp [rootBoxFamily, physicalRootBox]
  exact (isOpen_lt ((continuous_fst.sub continuous_const).abs) continuous_const).inter
    (isOpen_lt ((continuous_snd.sub continuous_const).abs) continuous_const)

theorem physicalRootUnion_nonempty (profile : PeriodicSimpleRootProfile)
    {ρ : ℝ} (hρ : 0 < ρ) : (physicalRootUnion profile ρ).Nonempty := by
  obtain ⟨r, hr⟩ := profile.roots_nonempty
  let i : RootLabel profile := (⟨r, hr⟩, 0)
  refine ⟨(profile.periodicRootPoint r 0, 1), ?_⟩
  exact mem_iUnion.mpr ⟨i, by simp [rootBoxFamily, physicalRootBox, i, hρ]⟩

theorem rootUnionPosteriorMass_pos (profile : PeriodicSimpleRootProfile)
    {ρ : ℝ} (hρ : 0 < ρ) (ε : ℝ) :
    0 < profilePhysicalPosteriorMeasure profile ε (physicalRootUnion profile ρ) := by
  let D := ∫ z : ℝ × ℝ, profileClassDensity profile ε z ∂volume
  have hD : 0 < D := profileClassDensity_integral_pos profile ε
  have hdensity_cont : Continuous (fun z : ℝ × ℝ =>
      profileClassDensity profile ε z / D) := by
    unfold profileClassDensity
      VPSP.P1PeriodicCleanFibreClass.PeriodicSimpleRootProfile.energy
      VPSP.P1PeriodicCleanFibreClass.PeriodicSimpleRootProfile.forward
      VPSP.P2ProfileGaussianDensity.gaussianPrior
    have hg : Continuous profile.g := profile.contDiff_three.continuous
    fun_prop
  have hdensity_pos (z : ℝ × ℝ) :
      0 < profileClassDensity profile ε z / D := by
    apply div_pos _ hD
    unfold profileClassDensity VPSP.P2ProfileGaussianDensity.gaussianPrior
    positivity
  have hac : (volume : Measure (ℝ × ℝ)) ≪
      profilePhysicalPosteriorMeasure profile ε := by
    unfold profilePhysicalPosteriorMeasure
    exact withDensity_absolutelyContinuous'
      hdensity_cont.measurable.ennreal_ofReal.aemeasurable
      (Filter.Eventually.of_forall fun z => by
        exact ne_of_gt (ENNReal.ofReal_pos.mpr (hdensity_pos z)))
  have hvol : 0 < (volume : Measure (ℝ × ℝ))
      (physicalRootUnion profile ρ) :=
    (physicalRootUnion_open profile ρ).measure_pos volume
      (physicalRootUnion_nonempty profile hρ)
  by_contra h
  have hzero : profilePhysicalPosteriorMeasure profile ε
      (physicalRootUnion profile ρ) = 0 :=
    le_antisymm (le_of_not_gt h) bot_le
  exact (ne_of_gt hvol) (hac hzero)

theorem rootConditionalPhysicalMeasure_probability
    (profile : PeriodicSimpleRootProfile) (ρ ε : ℝ) (hρ : 0 < ρ) :
    IsProbabilityMeasure (rootConditionalPhysicalMeasure profile ρ ε) := by
  unfold rootConditionalPhysicalMeasure
  exact ProbabilityTheory.cond_isProbabilityMeasure
    (ne_of_gt (rootUnionPosteriorMass_pos profile hρ ε))

theorem rootConditional_mutuallySingular_atomic
    (profile : PeriodicSimpleRootProfile) (ρ : ℝ)
    (ε : ℝ) :
    (rootConditionalPhysicalMeasure profile ρ ε).MutuallySingular
      (physicalRootAtomicLimit profile) := by
  refine ⟨rootPlane, rootPlane_measurable,
    rootConditionalPhysicalMeasure_rootPlane_zero profile ρ ε, ?_⟩
  have hsum := measure_add_measure_compl
    (μ := physicalRootAtomicLimit profile) rootPlane_measurable
  rw [physicalRootAtomicLimit_rootPlane, measure_univ] at hsum
  simpa using hsum

theorem rootConditional_fullVariation_mass_two
    (profile : PeriodicSimpleRootProfile) {ρ : ℝ} (hρ : 0 < ρ)
    (ε : ℝ) :
    (((rootConditionalPhysicalMeasure profile ρ ε).toSignedMeasure -
      (physicalRootAtomicLimit profile).toSignedMeasure).totalVariation)
      Set.univ = 2 := by
  letI : IsProbabilityMeasure (rootConditionalPhysicalMeasure profile ρ ε) :=
    rootConditionalPhysicalMeasure_probability profile ρ ε hρ
  let j : JordanDecomposition (ℝ × ℝ) :=
    ⟨rootConditionalPhysicalMeasure profile ρ ε,
      physicalRootAtomicLimit profile,
      rootConditional_mutuallySingular_atomic profile ρ ε⟩
  have hj : (rootConditionalPhysicalMeasure profile ρ ε).toSignedMeasure -
      (physicalRootAtomicLimit profile).toSignedMeasure = j.toSignedMeasure := rfl
  rw [SignedMeasure.totalVariation, SignedMeasure.toJordanDecomposition_eq hj,
    Measure.add_apply, measure_univ, measure_univ]
  norm_num

theorem rootConditional_probabilityTV_one
    (profile : PeriodicSimpleRootProfile) {ρ : ℝ} (hρ : 0 < ρ)
    (ε : ℝ) :
    (1 / 2 : ℝ≥0∞) *
      ((((rootConditionalPhysicalMeasure profile ρ ε).toSignedMeasure -
        (physicalRootAtomicLimit profile).toSignedMeasure).totalVariation)
        Set.univ) = 1 := by
  rw [rootConditional_fullVariation_mass_two profile hρ ε]
  simpa [one_div] using
    (ENNReal.inv_mul_cancel (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num))

end
end VPSP.N3ProfileRootConditionalTVBoundary20260927

#print axioms VPSP.N3ProfileRootConditionalTVBoundary20260927.rootUnionPosteriorMass_pos
#print axioms VPSP.N3ProfileRootConditionalTVBoundary20260927.rootConditional_mutuallySingular_atomic
#print axioms VPSP.N3ProfileRootConditionalTVBoundary20260927.rootConditional_fullVariation_mass_two
#print axioms VPSP.N3ProfileRootConditionalTVBoundary20260927.rootConditional_probabilityTV_one
