import Research.NoiseSelectedRectification.P2ProfileRootCountability

/-!
# Literal low-energy complement for the profile calibration

The root-profile exterior gap is a one-dimensional statement about `g`.  This
module proves the genuinely two-dimensional consequence needed by a Gaussian
posterior: outside the literal selected sheet strip and all literal root
tubes, the actual residual energy of `F_g` is bounded below.  The proof uses a
physical dichotomy in the vertical coordinate; it does not use an atlas
allocation, a posterior tail, or a supplied summability budget.
-/

namespace VPSP.P2ProfileLiteralComplementGap

open Set
open VPSP.P1UniformlySeparatedCleanFibreClass
open VPSP.P1UniformlySeparatedCleanFibreClass.UniformlySeparatedSimpleRootProfile
open VPSP.P2StrictProfileTubeGeometry

noncomputable section

/-- The literal physical allocation for the first profile theorem route. -/
def strictProfileTubeUnion (profile : UniformlySeparatedSimpleRootProfile) (rho : ℝ) :
    Set (ℝ × ℝ) :=
  strictProfileSheetTube ∪ ⋃ r ∈ profile.roots, strictProfileRootTube r rho

/-- The physical allocation is measurable because the root indexing type is
derived countable from literal separation.  No auxiliary chart enumeration is
introduced. -/
theorem measurableSet_strictProfileTubeUnion
    (profile : UniformlySeparatedSimpleRootProfile) (rho : ℝ) :
    MeasurableSet (strictProfileTubeUnion profile rho) := by
  letI : Countable profile.roots := VPSP.P2ProfileRootCountability.root_set_countable profile
  unfold strictProfileTubeUnion
  apply MeasurableSet.union measurableSet_strictProfileSheetTube
  rw [show (⋃ r ∈ profile.roots, strictProfileRootTube r rho) =
      ⋃ r : profile.roots, strictProfileRootTube (r : ℝ) rho by
    ext z
    simp]
  exact MeasurableSet.iUnion fun r => measurableSet_strictProfileRootTube (r : ℝ) rho

/-- On the physical complement of the selected sheet and all root tubes, the
genuine squared residual has a uniform positive lower bound.  The two cases
are disjoint: either the point is vertically away from `y = 1`, in which case
the second residual is large, or it is near `y = 1`, in which case it is
outside every root interval and the exterior gap makes the first residual
large. -/
theorem energy_lower_bound_outside_strictProfileTubeUnion
    (profile : UniformlySeparatedSimpleRootProfile) :
    ∃ rho eta : ℝ, 0 < rho ∧ 0 < eta ∧
      ∀ z ∉ strictProfileTubeUnion profile rho,
        min (rho ^ 2 / 4) (eta ^ 2 / 4) ≤ profile.energy z := by
  rcases profile.exists_literal_exterior_gap with ⟨rho, eta, hrho, heta, hgap⟩
  refine ⟨rho, eta, hrho, heta, ?_⟩
  intro z hz
  have hsheet : z ∉ strictProfileSheetTube := by
    intro hzsheet
    exact hz (Or.inl hzsheet)
  have hyhalf : (1 / 2 : ℝ) ≤ |z.2| := by
    change ¬ |z.2| < (1 / 2 : ℝ) at hsheet
    exact le_of_not_gt hsheet
  by_cases hyfar : rho ≤ |z.2 - 1|
  · have hy_sq : (1 / 4 : ℝ) ≤ z.2 ^ 2 := by
      have hnonneg : 0 ≤ |z.2| := abs_nonneg _
      have hsq := sq_le_sq₀ (show 0 ≤ (1 / 2 : ℝ) by norm_num) hnonneg
      norm_num [sq_abs] at hsq ⊢
      exact hsq.mpr hyhalf
    have hyfar_sq : rho ^ 2 ≤ (z.2 - 1) ^ 2 := by
      have hnonneg : 0 ≤ |z.2 - 1| := abs_nonneg _
      have := sq_le_sq₀ (show 0 ≤ rho from hrho.le) hnonneg
      simpa [sq_abs] using this.mpr hyfar
    have hproduct : rho ^ 2 / 4 ≤ z.2 ^ 2 * (z.2 - 1) ^ 2 := by
      calc
        rho ^ 2 / 4 = (1 / 4 : ℝ) * rho ^ 2 := by ring
        _ ≤ z.2 ^ 2 * (z.2 - 1) ^ 2 :=
          mul_le_mul hy_sq hyfar_sq (sq_nonneg _) (by positivity)
    have henergy : rho ^ 2 / 4 ≤ profile.energy z := by
      unfold energy forward
      nlinarith [sq_nonneg (z.2 * profile.g z.1)]
    exact (min_le_left _ _).trans henergy
  · have hynear : |z.2 - 1| < rho := lt_of_not_ge hyfar
    have hxaway : ∀ r ∈ profile.roots, rho ≤ |z.1 - r| := by
      intro r hr
      by_contra hnot
      have hxnear : |z.1 - r| < rho := lt_of_not_ge hnot
      apply hz
      right
      exact Set.mem_iUnion.2 ⟨r, Set.mem_iUnion.2 ⟨hr, ⟨hxnear, hynear⟩⟩⟩
    have hg : eta ≤ |profile.g z.1| := hgap z.1 hxaway
    have hy_sq : (1 / 4 : ℝ) ≤ z.2 ^ 2 := by
      have hnonneg : 0 ≤ |z.2| := abs_nonneg _
      have hsq := sq_le_sq₀ (show 0 ≤ (1 / 2 : ℝ) by norm_num) hnonneg
      norm_num [sq_abs] at hsq ⊢
      exact hsq.mpr hyhalf
    have hg_sq : eta ^ 2 ≤ profile.g z.1 ^ 2 := by
      have hnonneg : 0 ≤ |profile.g z.1| := abs_nonneg _
      have := sq_le_sq₀ (show 0 ≤ eta from heta.le) hnonneg
      simpa [sq_abs] using this.mpr hg
    have hproduct : eta ^ 2 / 4 ≤ z.2 ^ 2 * profile.g z.1 ^ 2 := by
      calc
        eta ^ 2 / 4 = (1 / 4 : ℝ) * eta ^ 2 := by ring
        _ ≤ z.2 ^ 2 * profile.g z.1 ^ 2 :=
          mul_le_mul hy_sq hg_sq (sq_nonneg _) (by positivity)
    have henergy : eta ^ 2 / 4 ≤ profile.energy z := by
      unfold energy forward
      nlinarith [sq_nonneg (z.2 * (z.2 - 1))]
    exact (min_le_right _ _).trans henergy

/-- The preceding positive gap yields the literal low-energy cover used by
the generic atlas-complement posterior lemma.  We use half the gap so that a
possible boundary point at equality cannot invalidate the cover. -/
theorem exists_lowEnergy_covered_by_strictProfileTubeUnion
    (profile : UniformlySeparatedSimpleRootProfile) :
    ∃ rho delta : ℝ, 0 < rho ∧ 0 < delta ∧
      ∀ z, profile.energy z ≤ delta → z ∈ strictProfileTubeUnion profile rho := by
  rcases energy_lower_bound_outside_strictProfileTubeUnion profile with
    ⟨rho, eta, hrho, heta, houtside⟩
  let gap : ℝ := min (rho ^ 2 / 4) (eta ^ 2 / 4)
  have hgap_pos : 0 < gap := by
    dsimp [gap]
    exact lt_min (by positivity) (by positivity)
  refine ⟨rho, gap / 2, hrho, by linarith, ?_⟩
  intro z henergy
  by_contra hzoutside
  have hgap_le : gap ≤ profile.energy z := houtside z hzoutside
  change profile.energy z ≤ gap / 2 at henergy
  linarith

end

end VPSP.P2ProfileLiteralComplementGap

#print axioms VPSP.P2ProfileLiteralComplementGap.energy_lower_bound_outside_strictProfileTubeUnion
#print axioms VPSP.P2ProfileLiteralComplementGap.exists_lowEnergy_covered_by_strictProfileTubeUnion
