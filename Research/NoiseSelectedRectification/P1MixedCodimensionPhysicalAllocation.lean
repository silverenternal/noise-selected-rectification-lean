import Research.NoiseSelectedRectification.P1StratifiedActualPosteriorLaw
import Research.NoiseSelectedRectification.P1MixedCodimensionPolynomialWitness
import Research.NoiseSelectedRectification.P1MixedCodimensionFullRescaledLaw

/-!
# Literal tube allocation for the mixed-codimension polynomial witness

The mixed witness has a codimension-one sheet and an isolated codimension-two
point.  Their convenient half-width normal windows overlap on their common
boundary, so using the two charts as two ``branches'' would double count
ambient posterior mass.  This module fixes that issue at the level at which
the posterior is actually integrated: the sheet keeps its full physical
window, and the isolated window is allocated only its set difference from
the sheet.  All remaining indices are empty and the cemetery is the literal
complement of the allocated union.

This is a real Borel physical tube allocation for one nonlinear map.  It does
not claim that a general clean fibre automatically admits such an allocation,
nor that the lower-codimension branch survives under the sheet's rescaling.
-/

namespace VPSP.P1MixedCodimensionPhysicalAllocation

open Filter Topology Set MeasureTheory
open VPSP.P1MixedCodimensionPolynomialWitness
open VPSP.P1StratifiedActualPosteriorLaw
open VPSP.P1MixedCodimensionFullRescaledLaw

noncomputable section

/-- The isolated component's literal ambient normal window. -/
def isolatedAmbientTube : Set (ℝ × ℝ) :=
  isolatedTubeCoordinate '' isolatedNormalTube

/-- The physical allocation removes the overlap before taking any integral:
index zero is the sheet, index one is the part of the isolated tube not
already owned by the sheet, and all later indices are empty. -/
def mixedTubeCell (_epsilon : ℝ) : ℕ → Set (ℝ × ℝ)
  | 0 => sheetHalfTube
  | 1 => isolatedAmbientTube \ sheetHalfTube
  | _ + 2 => ∅

/-- The union of the two genuinely allocated physical tube cells. -/
def mixedAllocatedTubeUnion : Set (ℝ × ℝ) :=
  sheetHalfTube ∪ isolatedAmbientTube

/-- The literal cemetery set: points in neither allocated tube. -/
def mixedTubeCemetery (_epsilon : ℝ) : Set (ℝ × ℝ) :=
  mixedAllocatedTubeUnionᶜ

theorem measurableSet_isolatedAmbientTube : MeasurableSet isolatedAmbientTube := by
  unfold isolatedAmbientTube
  exact measurableSet_isolatedTubeCoordinate_image_isolatedNormalTube

theorem measurableSet_mixedTubeCell (epsilon : ℝ) (i : ℕ) :
    MeasurableSet (mixedTubeCell epsilon i) := by
  cases i with
  | zero => exact MeasurableSet.univ.prod measurableSet_Icc
  | succ i =>
      cases i with
      | zero =>
          exact measurableSet_isolatedAmbientTube.diff
            (MeasurableSet.univ.prod measurableSet_Icc)
      | succ _ => simp [mixedTubeCell]

theorem mixedTubeCell_zero (epsilon : ℝ) :
    mixedTubeCell epsilon 0 = sheetHalfTube := rfl

theorem mixedTubeCell_one (epsilon : ℝ) :
    mixedTubeCell epsilon 1 = isolatedAmbientTube \ sheetHalfTube := rfl

theorem mixedTubeCell_ge_two (epsilon : ℝ) {i : ℕ} (hi : 2 ≤ i) :
    mixedTubeCell epsilon i = ∅ := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hi
  rw [hj]
  simp [mixedTubeCell]

/-- Exact union identity.  This is the decisive no-double-counting statement:
the chart-overlap is assigned to the sheet rather than silently appearing in
both local numerators. -/
theorem iUnion_mixedTubeCell_eq_allocatedUnion (epsilon : ℝ) :
    (⋃ i : ℕ, mixedTubeCell epsilon i) = mixedAllocatedTubeUnion := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hxi⟩
    cases i with
    | zero => exact Or.inl hxi
    | succ i =>
        cases i with
        | zero => exact Or.inr hxi.1
        | succ i => simp [mixedTubeCell] at hxi
  · intro hx
    rcases hx with hx | hx
    · exact ⟨0, hx⟩
    · by_cases hsheet : x ∈ sheetHalfTube
      · exact ⟨0, hsheet⟩
      · exact ⟨1, ⟨hx, hsheet⟩⟩

theorem mixedTubeCell_pairwise_disjoint (epsilon : ℝ) :
    Pairwise (Function.onFun Disjoint (mixedTubeCell epsilon)) := by
  intro i j hij
  change Disjoint (mixedTubeCell epsilon i) (mixedTubeCell epsilon j)
  by_cases hi0 : i = 0
  · subst i
    by_cases hj0 : j = 0
    · exact False.elim (hij hj0.symm)
    by_cases hj1 : j = 1
    · subst j
      exact Set.disjoint_sdiff_right
    have hj2 : 2 ≤ j := by omega
    rw [mixedTubeCell_zero, mixedTubeCell_ge_two epsilon hj2]
    simp
  by_cases hi1 : i = 1
  · subst i
    by_cases hj0 : j = 0
    · subst j
      exact Set.disjoint_sdiff_right.symm
    by_cases hj1 : j = 1
    · exact False.elim (hij hj1.symm)
    have hj2 : 2 ≤ j := by omega
    rw [mixedTubeCell_one, mixedTubeCell_ge_two epsilon hj2]
    simp
  have hi2 : 2 ≤ i := by omega
  rw [mixedTubeCell_ge_two epsilon hi2]
  simp

/-- The concrete allocation, with a literal physical cemetery.  It can be
passed directly to the actual-posterior reassembly theorem; no abstract
cross-stratum incidence or complement-mass scalar is present. -/
def mixedPhysicalTubeAllocation : PhysicalTubeAllocation (ℝ × ℝ) where
  cell := mixedTubeCell
  cell_measurable := measurableSet_mixedTubeCell
  cell_pairwise_disjoint := mixedTubeCell_pairwise_disjoint
  cemetery := mixedTubeCemetery
  cemetery_eq_compl_iUnion := by
    intro epsilon
    rw [mixedTubeCemetery, iUnion_mixedTubeCell_eq_allocatedUnion]

/-- The cemetery is exactly the complement of the two physical normal
windows. -/
theorem mixedPhysicalTubeAllocation_cemetery (epsilon : ℝ) :
    mixedPhysicalTubeAllocation.cemetery epsilon = mixedAllocatedTubeUnionᶜ := rfl

/-- The actual low-energy cover from the polynomial map lies in the allocated
tube union.  Thus the allocation is connected to the nonlinear residual,
rather than merely partitioning arbitrary ambient sets. -/
theorem lowEnergy_mem_mixedAllocatedTubeUnion (x : ℝ × ℝ)
    (hx : mixedEnergy x ≤ (1 / 16 : ℝ)) :
    x ∈ mixedAllocatedTubeUnion := by
  rcases lowEnergy_mem_sheetHalfTube_or_isolatedNormalTubeImage x hx with hsheet | hisolated
  · exact Or.inl hsheet
  · exact Or.inr hisolated

/-- The literal cemetery has the same fixed residual-energy gap as the
outside-normal-window region.  This proves an actual geometric suppression
route for its posterior contribution; it is not a caller-supplied
`complementMass` assumption. -/
theorem mixedEnergy_ge_one_sixteenth_on_mixedTubeCemetery
    {epsilon : ℝ} {x : ℝ × ℝ} (hx : x ∈ mixedTubeCemetery epsilon) :
    (1 / 16 : ℝ) ≤ mixedEnergy x := by
  by_contra hgap
  have hlow : mixedEnergy x ≤ (1 / 16 : ℝ) := le_of_not_ge hgap
  have hin : x ∈ mixedAllocatedTubeUnion := lowEnergy_mem_mixedAllocatedTubeUnion x hlow
  exact hx hin

/-- The actual sheet normal rescaling around the noncompact codimension-one
component. -/
def sheetNormalRescaling (epsilon s w : ℝ) : ℝ × ℝ := (s, epsilon * w)

/-- The actual isotropic rescaling around the isolated codimension-two
component.  The first coordinate is intentionally retained: this is not a
one-dimensional surrogate for the isolated normal geometry. -/
def isolatedNormalRescaling (epsilon u v : ℝ) : ℝ × ℝ := (epsilon * u, 1 + epsilon * v)

private theorem tendsto_right_mul_const_zero (w : ℝ) :
    Tendsto (fun epsilon : ℝ => epsilon * w) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hid : Tendsto (fun epsilon : ℝ => epsilon) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    change Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)
    exact tendsto_id.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from inf_le_left)
  have hw : Tendsto (fun _ : ℝ => w) (𝓝[>] (0 : ℝ)) (𝓝 w) := tendsto_const_nhds
  simpa using hid.mul hw

/-- The sheet's physical allocation has normal trace one.  More precisely,
every fixed rescaled normal coordinate belongs to the sheet-owned cell for
all sufficiently small positive noise. -/
theorem eventually_mem_sheetCell_on_sheetNormalRescaling (s w : ℝ) :
    ∀ᶠ epsilon : ℝ in (𝓝[>] (0 : ℝ)),
      sheetNormalRescaling epsilon s w ∈ mixedTubeCell epsilon 0 := by
  have hsmall : ∀ᶠ epsilon : ℝ in (𝓝[>] (0 : ℝ)),
      epsilon * w ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) :=
    (tendsto_right_mul_const_zero w).eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
  filter_upwards [hsmall] with epsilon hepsilon
  exact ⟨Set.mem_univ _, hepsilon.1.le, hepsilon.2.le⟩

/-- The allocated isolated tube has normal trace one on the isolated normal
coordinates.  Its overlap with the sheet window is removed *before* this
limit: for every fixed isolated normal coordinate the vertical coordinate is
strictly above the sheet boundary once noise is sufficiently small. -/
theorem eventually_mem_isolatedCell_on_isolatedNormalRescaling (u v : ℝ) :
    ∀ᶠ epsilon : ℝ in (𝓝[>] (0 : ℝ)),
      isolatedNormalRescaling epsilon u v ∈ mixedTubeCell epsilon 1 := by
  have hsmall : ∀ᶠ epsilon : ℝ in (𝓝[>] (0 : ℝ)),
      epsilon * v ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) :=
    (tendsto_right_mul_const_zero v).eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
  filter_upwards [hsmall] with epsilon hepsilon
  change (epsilon * u, 1 + epsilon * v) ∈ isolatedAmbientTube \ sheetHalfTube
  constructor
  · rw [isolatedAmbientTube, isolatedTubeCoordinate_image_isolatedNormalTube]
    exact ⟨Set.mem_univ _, by linarith [hepsilon.1], by linarith [hepsilon.2]⟩
  · intro hsheet
    have hy : -(1 / 2 : ℝ) ≤ 1 + epsilon * v ∧ 1 + epsilon * v ≤ 1 / 2 := hsheet.2
    linarith [hepsilon.1]

/-- Normalized posterior mass of one literal allocated cell.  This uses the
same ambient posterior density as the final finite-noise law; it is not a
chartwise proxy mass. -/
def mixedAllocatedCellPosteriorMass (epsilon : ℝ) (i : ℕ) : ℝ :=
  ∫ x in mixedPhysicalTubeAllocation.cell epsilon i, mixedPosteriorWeight epsilon x ∂volume

theorem mixedAllocatedCellOnePosteriorMass_le_isolatedTubeMass (epsilon : ℝ) :
    mixedAllocatedCellPosteriorMass epsilon 1 ≤
      ∫ x in isolatedAmbientTube, mixedPosteriorWeight epsilon x ∂volume := by
  unfold mixedAllocatedCellPosteriorMass mixedPhysicalTubeAllocation
  apply setIntegral_mono_set (integrable_mixedPosteriorWeight epsilon).integrableOn
  · exact Filter.Eventually.of_forall fun x => mixedPosteriorWeight_nonneg epsilon x
  · exact Filter.Eventually.of_forall fun x hx => hx.1

/-- The lower-order isolated physical branch disappears under the actual
normalized posterior.  This is the variable-codimension suppression needed
by the witness: the assertion is proved for the disjoint allocated cell,
not only for an overlapping chart window. -/
theorem mixedAllocatedCellOnePosteriorMass_tendsto_zero :
    Tendsto (fun epsilon : ℝ => mixedAllocatedCellPosteriorMass epsilon 1)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hnonneg : ∀ᶠ epsilon : ℝ in (𝓝[>] (0 : ℝ)),
      0 ≤ mixedAllocatedCellPosteriorMass epsilon 1 := by
    filter_upwards with epsilon
    exact integral_nonneg fun x => mixedPosteriorWeight_nonneg epsilon x
  have hupper : ∀ᶠ epsilon : ℝ in (𝓝[>] (0 : ℝ)),
      mixedAllocatedCellPosteriorMass epsilon 1 ≤
        ∫ x in isolatedAmbientTube, mixedPosteriorWeight epsilon x ∂volume :=
    Filter.Eventually.of_forall mixedAllocatedCellOnePosteriorMass_le_isolatedTubeMass
  have hlimit : Tendsto (fun epsilon : ℝ =>
      ∫ x in isolatedAmbientTube, mixedPosteriorWeight epsilon x ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [isolatedAmbientTube] using
      mixedPosteriorWeight_isolatedNormalTube_mass_tendsto_zero
  exact squeeze_zero' hnonneg hupper hlimit

/-- The literal cemetery of the disjoint allocation is contained in the
physical exterior region already controlled by the polynomial energy gap. -/
theorem mixedTubeCemetery_subset_outsideNormalWindows (epsilon : ℝ) :
    mixedTubeCemetery epsilon ⊆ outsideNormalWindows := by
  intro x hx
  have hnot_sheet : x ∉ sheetHalfTube := by
    intro hsheet
    apply hx
    exact Or.inl hsheet
  rcases sheetHalfTube_compl_subset_isolatedTube_or_outsideNormalWindows hnot_sheet with
    hisolated | houtside
  · exfalso
    apply hx
    exact Or.inr hisolated
  · exact houtside

/-- The actual posterior mass of the literal allocation cemetery vanishes.
Together with the preceding theorem this accounts separately for every
non-sheet physical piece, rather than obtaining a single unstructured remainder. -/
theorem mixedTubeCemeteryPosteriorMass_tendsto_zero :
    Tendsto (fun epsilon : ℝ =>
      ∫ x in mixedTubeCemetery epsilon, mixedPosteriorWeight epsilon x ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hnonneg : ∀ᶠ epsilon : ℝ in (𝓝[>] (0 : ℝ)),
      0 ≤ ∫ x in mixedTubeCemetery epsilon, mixedPosteriorWeight epsilon x ∂volume := by
    filter_upwards with epsilon
    exact integral_nonneg fun x => mixedPosteriorWeight_nonneg epsilon x
  have hupper : ∀ᶠ epsilon : ℝ in (𝓝[>] (0 : ℝ)),
      (∫ x in mixedTubeCemetery epsilon, mixedPosteriorWeight epsilon x ∂volume) ≤
        ∫ x in outsideNormalWindows, mixedPosteriorWeight epsilon x ∂volume := by
    filter_upwards with epsilon
    apply setIntegral_mono_set (integrable_mixedPosteriorWeight epsilon).integrableOn
    · exact Filter.Eventually.of_forall fun x => mixedPosteriorWeight_nonneg epsilon x
    · exact Filter.Eventually.of_forall fun x hx =>
        mixedTubeCemetery_subset_outsideNormalWindows epsilon hx
  exact squeeze_zero' hnonneg hupper mixedPosteriorWeight_outsideNormalWindows_mass_tendsto_zero

/-- The generic actual-posterior interface is instantiated with the literal
polynomial density and its literal evidence.  This makes the allocation below
available to the same finite-noise `withDensity` construction as the general
O2 reassembly theorem. -/
def mixedNormalizedPosteriorKernel : NormalizedPosteriorKernel (volume : Measure (ℝ × ℝ)) where
  density := mixedPosteriorDensity
  density_measurable := fun epsilon => (continuous_mixedPosteriorDensity epsilon).measurable
  density_nonneg := mixedPosteriorDensity_nonneg
  density_integrable := integrable_mixedPosteriorDensity
  evidence := mixedEvidence
  evidence_eq_integral := by
    intro epsilon
    rfl
  evidence_pos := mixedEvidence_pos

/-- The selected sheet is the only physical branch that remains non-cemetery
under the sheet-rescaling transport. -/
theorem collapsedRescaledSheetMap_on_mixedTubeCell_zero
    (epsilon : ℝ) {x : ℝ × ℝ} (hx : x ∈ mixedTubeCell epsilon 0) :
    collapsedRescaledSheetMap epsilon x = (x.1, x.2 / epsilon) := by
  classical
  unfold collapsedRescaledSheetMap
  simpa only [mixedTubeCell_zero] using if_pos hx

/-- The isolated codimension-two tube is a physically allocated branch, but
at the codimension-one rescaling it is deliberately sent to the explicit
cemetery rather than being silently counted as sheet mass. -/
theorem collapsedRescaledSheetMap_on_mixedTubeCell_one
    (epsilon : ℝ) {x : ℝ × ℝ} (hx : x ∈ mixedTubeCell epsilon 1) :
    collapsedRescaledSheetMap epsilon x = (0, 0) := by
  classical
  have hnot_sheet : x ∉ sheetHalfTube := by
    simpa only [mixedTubeCell_one] using hx.2
  simp [collapsedRescaledSheetMap, hnot_sheet]

/-- The literal ambient exterior of both allocated tube branches is also sent
to the same named cemetery point. -/
theorem collapsedRescaledSheetMap_on_mixedTubeCemetery
    (epsilon : ℝ) {x : ℝ × ℝ} (hx : x ∈ mixedTubeCemetery epsilon) :
    collapsedRescaledSheetMap epsilon x = (0, 0) := by
  classical
  have hnot_sheet : x ∉ sheetHalfTube := by
    intro hsheet
    apply hx
    exact Or.inl hsheet
  simp [collapsedRescaledSheetMap, hnot_sheet]

/-- Exact finite-noise numerator reassembly for the genuine nonlinear mixed
witness.  The identity contains all three physical pieces: the sheet,
the non-overlapping allocated part of the isolated tube, and the literal
exterior cemetery.  It is derived from measurable disjoint cells and the
ambient density, with no proxy-law or scalar complement premise. -/
theorem mixed_fullTubeNumerator_eq_tsum_allocated_add_cemetery
    (test : ℝ × ℝ → ℝ)
    (htest : VPSP.P1StratifiedTaggedPosteriorLaw.IsUnitBoundedLipschitz test)
    (epsilon : ℝ) :
    fullTubeNumerator mixedNormalizedPosteriorKernel collapsedRescaledSheetMap test epsilon =
      (∑' i, allocatedTubeNumerator mixedPhysicalTubeAllocation mixedNormalizedPosteriorKernel
        collapsedRescaledSheetMap test epsilon i) +
        cemeteryTubeNumerator mixedPhysicalTubeAllocation mixedNormalizedPosteriorKernel
          collapsedRescaledSheetMap test epsilon := by
  exact fullTubeNumerator_eq_tsum_allocated_add_cemetery
    mixedPhysicalTubeAllocation mixedNormalizedPosteriorKernel collapsedRescaledSheetMap
    measurable_collapsedRescaledSheetMap test htest epsilon

/-- The generic normalized pushforward associated with the physical allocation
is literally the already named finite-noise collapsed posterior law. -/
theorem pushedPosteriorLaw_mixedNormalizedPosteriorKernel_eq_collapsed
    (epsilon : ℝ) :
    pushedPosteriorLaw mixedNormalizedPosteriorKernel collapsedRescaledSheetMap epsilon =
      collapsedRescaledSheetMeasure epsilon := by
  rfl

/-- Exact physical-branch reassembly of every bounded-Lipschitz observable of
the *actual* finite-noise posterior law.  Unlike a selected-chart identity,
the right side retains the allocated isolated-tube contribution and the
literal exterior cemetery contribution separately before normalization. -/
theorem integral_test_collapsedRescaledSheetMeasure_eq_physicalAllocation
    (test : ℝ × ℝ → ℝ)
    (htest : VPSP.P1StratifiedTaggedPosteriorLaw.IsUnitBoundedLipschitz test)
    (epsilon : ℝ) :
    (∫ p, test p ∂collapsedRescaledSheetMeasure epsilon) =
      ((∑' i, allocatedTubeNumerator mixedPhysicalTubeAllocation mixedNormalizedPosteriorKernel
          collapsedRescaledSheetMap test epsilon i) +
        cemeteryTubeNumerator mixedPhysicalTubeAllocation mixedNormalizedPosteriorKernel
          collapsedRescaledSheetMap test epsilon) / mixedEvidence epsilon := by
  rw [← pushedPosteriorLaw_mixedNormalizedPosteriorKernel_eq_collapsed]
  rw [integral_test_pushedPosteriorLaw_eq_normalized_fullNumerator
    mixedNormalizedPosteriorKernel collapsedRescaledSheetMap
    measurable_collapsedRescaledSheetMap test htest epsilon]
  rw [mixed_fullTubeNumerator_eq_tsum_allocated_add_cemetery test htest epsilon]
  rfl

/-- The existing complete bounded-Lipschitz limit of the witness is therefore
a limit of the same literal physical-allocation law, not a different
selected-chart surrogate.  The codimension-two allocated cell is still
present in every finite-noise numerator; it is only sent to the explicitly
named cemetery by the leading codimension-one rescaling. -/
theorem mixedPhysicalAllocation_boundedLipschitzConverges :
    VPSP.P1StratifiedTaggedPosteriorLaw.BoundedLipschitzConverges
      (fun epsilon =>
        pushedPosteriorLaw mixedNormalizedPosteriorKernel collapsedRescaledSheetMap epsilon)
      VPSP.P1MixedCodimensionRescaledSheet.sheetRescaledLimitMeasure := by
  have hlaw : (fun epsilon : ℝ =>
      pushedPosteriorLaw mixedNormalizedPosteriorKernel collapsedRescaledSheetMap epsilon) =
      collapsedRescaledSheetMeasure := by
    funext epsilon
    exact pushedPosteriorLaw_mixedNormalizedPosteriorKernel_eq_collapsed epsilon
  rw [hlaw]
  intro test htest
  exact collapsedRescaledSheetMeasure_boundedLipschitzConverges test htest

end

end VPSP.P1MixedCodimensionPhysicalAllocation

#print axioms VPSP.P1MixedCodimensionPhysicalAllocation.iUnion_mixedTubeCell_eq_allocatedUnion
#print axioms VPSP.P1MixedCodimensionPhysicalAllocation.mixedTubeCell_pairwise_disjoint
#print axioms VPSP.P1MixedCodimensionPhysicalAllocation.lowEnergy_mem_mixedAllocatedTubeUnion
#print axioms VPSP.P1MixedCodimensionPhysicalAllocation.mixedEnergy_ge_one_sixteenth_on_mixedTubeCemetery
#print axioms VPSP.P1MixedCodimensionPhysicalAllocation.eventually_mem_sheetCell_on_sheetNormalRescaling
#print axioms VPSP.P1MixedCodimensionPhysicalAllocation.eventually_mem_isolatedCell_on_isolatedNormalRescaling
#print axioms VPSP.P1MixedCodimensionPhysicalAllocation.mixedAllocatedCellOnePosteriorMass_tendsto_zero
#print axioms VPSP.P1MixedCodimensionPhysicalAllocation.mixedTubeCemeteryPosteriorMass_tendsto_zero
#print axioms VPSP.P1MixedCodimensionPhysicalAllocation.mixed_fullTubeNumerator_eq_tsum_allocated_add_cemetery
#print axioms VPSP.P1MixedCodimensionPhysicalAllocation.pushedPosteriorLaw_mixedNormalizedPosteriorKernel_eq_collapsed
#print axioms VPSP.P1MixedCodimensionPhysicalAllocation.integral_test_collapsedRescaledSheetMeasure_eq_physicalAllocation
#print axioms VPSP.P1MixedCodimensionPhysicalAllocation.mixedPhysicalAllocation_boundedLipschitzConverges
