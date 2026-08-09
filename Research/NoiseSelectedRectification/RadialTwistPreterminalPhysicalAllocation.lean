import Research.NoiseSelectedRectification.RadialTwistPreterminalPhasePartition
import Research.NoiseSelectedRectification.RadialTwistBalancedBadTubeMass

/-!
# A literal preterminal regular/caustic/exterior source allocation

The full zero-refresh radial quotient must be estimated on one physical source
partition.  This file makes that partition explicit.  Its caustic component is
the countable union of genuine odd-phase squared-radius bands; its regular
component is the literal remote complement of those bands; and its exterior
component is the non-remote region.  The construction is independent of the
refresh, time, target, and any finite truncation.

This is deliberately only an allocation theorem.  It proves neither a kernel
envelope nor a quotient limit.  Later R0 estimates for the scalar denominator
and vector numerator must use these exact same three sets.
-/

namespace VPSP.RadialTwistPreterminalPhysicalAllocation

open Set MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.RadialTwistCausticRadiusSummability
open VPSP.RadialTwistPreterminalPhasePartition
open VPSP.RadialTwistBalancedPhaseGeometry
open VPSP.RadialTwistBalancedBadTubeMass

noncomputable section

/-- A fixed quarter-half-period squared-radius half-width.  This choice leaves
an explicit regular region on both sides of every odd-phase caustic circle. -/
def preterminalCausticHalfWidth (kappa : ℝ) : ℝ :=
  preterminalPhaseWidth kappa / 4

theorem preterminalCausticHalfWidth_pos {kappa : ℝ} (hkappa : 0 < kappa) :
    0 < preterminalCausticHalfWidth kappa := by
  unfold preterminalCausticHalfWidth
  positivity [preterminalPhaseWidth_pos hkappa]

theorem two_mul_preterminalCausticHalfWidth_lt_spacing
    {kappa : ℝ} (hkappa : 0 < kappa) :
    2 * preterminalCausticHalfWidth kappa < 2 * Real.pi / kappa := by
  unfold preterminalCausticHalfWidth preterminalPhaseWidth
  have hwidth : 0 < Real.pi / kappa := by positivity
  calc
    2 * (Real.pi / kappa / 4) = (Real.pi / kappa) / 2 := by ring
    _ < 2 * (Real.pi / kappa) := by nlinarith
    _ = 2 * Real.pi / kappa := by ring

theorem preterminalCausticHalfWidth_le_phaseWidth
    {kappa : ℝ} (hkappa : 0 < kappa) :
    preterminalCausticHalfWidth kappa ≤ preterminalPhaseWidth kappa := by
  unfold preterminalCausticHalfWidth
  have hwidth : 0 ≤ preterminalPhaseWidth kappa :=
    (preterminalPhaseWidth_pos hkappa).le
  linarith

/-- The actual planar source band around the `n`th positive odd-phase caustic.
The source band is defined in squared radius, so it is a physical annulus, not
an index-level allocation convention. -/
def preterminalCausticSourceTube (kappa : ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  positiveCausticSourceTube kappa (preterminalCausticHalfWidth kappa) n

theorem measurableSet_preterminalCausticSourceTube (kappa : ℝ) (n : ℕ) :
    MeasurableSet (preterminalCausticSourceTube kappa n) := by
  exact measurableSet_positiveCausticSourceTube _ _ _

theorem pairwise_disjoint_preterminalCausticSourceTube
    {kappa : ℝ} (hkappa : 0 < kappa) :
    Pairwise fun m n : ℕ =>
      Disjoint (preterminalCausticSourceTube kappa m)
        (preterminalCausticSourceTube kappa n) := by
  intro m n hmn
  exact pairwise_disjoint_positiveCausticSourceTube hkappa
    (two_mul_preterminalCausticHalfWidth_lt_spacing hkappa) hmn

theorem positiveCausticRadiusSq_ge_four_add_phaseWidth
    {kappa : ℝ} (hkappa : 0 < kappa) (n : ℕ) :
    4 + preterminalPhaseWidth kappa ≤ positiveCausticRadiusSq kappa n := by
  unfold preterminalPhaseWidth positiveCausticRadiusSq
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdiv : 0 ≤ (2 * (n : ℝ) * Real.pi) / kappa := by positivity
  have hrewrite :
      ((2 * (n : ℝ) + 1) * Real.pi) / kappa =
        (2 * (n : ℝ) * Real.pi) / kappa + Real.pi / kappa := by
    field_simp [ne_of_gt hkappa]
  rw [hrewrite]
  linarith

theorem preterminalCausticSourceTube_subset_remote
    {kappa : ℝ} (hkappa : 0 < kappa) (n : ℕ) :
    preterminalCausticSourceTube kappa n ⊆
      {x : ℝ × ℝ | 4 ≤ radiusSquared x} := by
  intro x hx
  change radiusSquared x ∈
    positiveCausticTube kappa (preterminalCausticHalfWidth kappa) n at hx
  have hlower := hx.1
  have hwidth := preterminalCausticHalfWidth_le_phaseWidth hkappa
  have hcenter := positiveCausticRadiusSq_ge_four_add_phaseWidth hkappa n
  have hinner : 4 ≤
      positiveCausticRadiusSq kappa n - preterminalCausticHalfWidth kappa := by
    linarith
  exact hinner.trans hlower

/-- The literal countable union of all remote caustic source bands. -/
def preterminalCausticSourceSet (kappa : ℝ) : Set (ℝ × ℝ) :=
  ⋃ n : ℕ, preterminalCausticSourceTube kappa n

theorem measurableSet_preterminalCausticSourceSet (kappa : ℝ) :
    MeasurableSet (preterminalCausticSourceSet kappa) := by
  unfold preterminalCausticSourceSet
  exact MeasurableSet.iUnion (fun n => measurableSet_preterminalCausticSourceTube _ n)

theorem preterminalCausticSourceSet_subset_remote
    {kappa : ℝ} (hkappa : 0 < kappa) :
    preterminalCausticSourceSet kappa ⊆ {x : ℝ × ℝ | 4 ≤ radiusSquared x} := by
  intro x hx
  rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
  exact preterminalCausticSourceTube_subset_remote hkappa n hn

/-- The remote regular component excludes exactly the literal caustic union. -/
def preterminalRegularSourceSet (kappa : ℝ) : Set (ℝ × ℝ) :=
  {x : ℝ × ℝ | 4 ≤ radiusSquared x} \ preterminalCausticSourceSet kappa

/-- The fixed regular label is exactly the phase-cell allocation with the
fixed caustic bands removed.  This is the set-level bridge needed before
phase-by-phase estimates may be summed into the named `regular` component:
it keeps the target-independent physical partition intact instead of
replacing it by a target-adaptive ``good'' set. -/
theorem preterminalRegularSourceSet_eq_iUnion_phaseCells_diff
    {kappa : ℝ} (hkappa : 0 < kappa) :
    preterminalRegularSourceSet kappa =
      (⋃ n : ℕ, preterminalRemotePhaseCell kappa n) \
        preterminalCausticSourceSet kappa := by
  unfold preterminalRegularSourceSet
  rw [iUnion_preterminalRemotePhaseCell hkappa]

/-- The exterior component is the literal non-remote source region. -/
def preterminalExteriorSourceSet : Set (ℝ × ℝ) :=
  {x : ℝ × ℝ | radiusSquared x < 4}

theorem measurableSet_preterminalRegularSourceSet (kappa : ℝ) :
    MeasurableSet (preterminalRegularSourceSet kappa) := by
  unfold preterminalRegularSourceSet
  have hradius : Continuous radiusSquared := by
    unfold radiusSquared
    fun_prop
  exact (measurableSet_Ici.preimage hradius.measurable).diff
    (measurableSet_preterminalCausticSourceSet kappa)

theorem measurableSet_preterminalExteriorSourceSet :
    MeasurableSet preterminalExteriorSourceSet := by
  unfold preterminalExteriorSourceSet
  have hradius : Continuous radiusSquared := by
    unfold radiusSquared
    fun_prop
  exact measurableSet_Iio.preimage hradius.measurable

theorem disjoint_preterminalRegular_caustic (kappa : ℝ) :
    Disjoint (preterminalRegularSourceSet kappa) (preterminalCausticSourceSet kappa) := by
  exact Set.disjoint_sdiff_left

theorem disjoint_preterminalExterior_remote :
    Disjoint preterminalExteriorSourceSet {x : ℝ × ℝ | 4 ≤ radiusSquared x} := by
  rw [Set.disjoint_left]
  intro x hxExterior hxRemote
  change radiusSquared x < 4 at hxExterior
  change 4 ≤ radiusSquared x at hxRemote
  exact (not_lt_of_ge hxRemote) hxExterior

theorem disjoint_preterminalExterior_caustic {kappa : ℝ} (hkappa : 0 < kappa) :
    Disjoint preterminalExteriorSourceSet (preterminalCausticSourceSet kappa) := by
  exact Disjoint.mono_right (preterminalCausticSourceSet_subset_remote hkappa)
    disjoint_preterminalExterior_remote

theorem disjoint_preterminalExterior_regular (kappa : ℝ) :
    Disjoint preterminalExteriorSourceSet (preterminalRegularSourceSet kappa) := by
  apply Disjoint.mono_right
  · intro x hx
    exact hx.1
  · exact disjoint_preterminalExterior_remote

/-- Exact physical three-way source partition.  This is the allocation that
P2-R0's regular, caustic, and exterior kernel bounds must share. -/
theorem preterminal_source_partition (kappa : ℝ) :
    preterminalRegularSourceSet kappa ∪ preterminalCausticSourceSet kappa ∪
        preterminalExteriorSourceSet = Set.univ := by
  ext x
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  by_cases hremote : 4 ≤ radiusSquared x
  · by_cases hcaustic : x ∈ preterminalCausticSourceSet kappa
    · exact Or.inl (Or.inr hcaustic)
    · exact Or.inl (Or.inl ⟨hremote, hcaustic⟩)
  · exact Or.inr (lt_of_not_ge hremote)

end

end VPSP.RadialTwistPreterminalPhysicalAllocation

#print axioms VPSP.RadialTwistPreterminalPhysicalAllocation.pairwise_disjoint_preterminalCausticSourceTube
#print axioms VPSP.RadialTwistPreterminalPhysicalAllocation.preterminalCausticSourceTube_subset_remote
#print axioms VPSP.RadialTwistPreterminalPhysicalAllocation.preterminalRegularSourceSet_eq_iUnion_phaseCells_diff
#print axioms VPSP.RadialTwistPreterminalPhysicalAllocation.preterminal_source_partition
