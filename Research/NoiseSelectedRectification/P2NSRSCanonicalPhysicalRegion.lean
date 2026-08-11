import Research.NoiseSelectedRectification.P2NSRSCanonicalGridCOV

/-!
# Canonical physical region and near-level nonescape for NSR-S

N2 must not accept a user-supplied atlas or an unrelated “good region”.  This
file therefore defines the raw geometric envelope directly as the union of the
N1 canonical owned COV sources.  Its complement has a literal residual
barrier under the corresponding geometric nonescape condition.  The later
`P2NSRSNearLevelPhysicalAllocation` module turns a countable selection over
the whole residual near-level set into the promoted Borel allocation.  It
must be used for posterior integrals because this raw union need not itself
be measurable; a zero-fibre-only allocation cannot inherit the near-level
barrier.

The union is not yet a countable *disjoint* tube allocation: producing the
Hausdorff/coarea cell masses remains dependent on N1's missing coarea bridge.
This module deliberately proves only the F-side allocation and nonescape
facts that do not require that bridge.
-/

namespace VPSP.P2NSRSCanonicalPhysicalRegion

open Set
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSStratumOwnership

noncomputable section

/-- The raw N2 geometric envelope is the union of the least reciprocal-grid N1 sources
over literal stratum points.  It is derived from the residual, target, literal
strata, and N1 geometry; it is not a field of `NSRSFibreSkeleton`.  Selecting
from the reciprocal grid, rather than from an opaque real witness, leaves one
countable quantitative source for future uniform nonescape estimates.  The
raw envelope is open; the selected countable allocation is still retained for
the one-cell numerator/denominator reassembly required later.
-/
def canonicalPhysicalRegion
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
  (hclean : HasCleanStratumCompatibility data)
  (howner : HasLocalStratumOwnership data) : Set (NSRSAmbient d) :=
  ⋃ alpha : ι, ⋃ x : data.stratum alpha,
    reciprocalGridCanonicalOwnedCOVCellSource data hclean howner alpha x

/-- The geometry-derived raw envelope is already Borel: it is an arbitrary
union of the same open metric-ball sources.  The later countable allocation
is therefore needed for common-cell reassembly, not to repair a hidden
measurability defect in the envelope. -/
theorem isOpen_canonicalPhysicalRegion
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data) :
    IsOpen (canonicalPhysicalRegion data hclean howner) := by
  unfold canonicalPhysicalRegion
  apply isOpen_iUnion
  intro alpha
  apply isOpen_iUnion
  intro x
  exact reciprocalGridCanonicalOwnedCOVCellSource_isOpen data hclean howner alpha x

theorem measurableSet_canonicalPhysicalRegion
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data) :
    MeasurableSet (canonicalPhysicalRegion data hclean howner) :=
  (isOpen_canonicalPhysicalRegion data hclean howner).measurableSet

/-- Every literal stratum point belongs to its canonical physical region. -/
theorem mem_canonicalPhysicalRegion_of_mem_stratum
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    x ∈ canonicalPhysicalRegion data hclean howner := by
  refine Set.mem_iUnion.2 ⟨alpha, ?_⟩
  refine Set.mem_iUnion.2 ⟨⟨x, hx⟩, ?_⟩
  exact mem_reciprocalGridCanonicalOwnedCOVCellSource data hclean howner alpha ⟨x, hx⟩

/-- The exact zero fibre is contained in the one canonical physical region.
This is derived from the literal fibre decomposition, rather than being an
extra allocation or coverage axiom. -/
theorem zeroFibre_subset_canonicalPhysicalRegion
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data) :
    data.zeroFibre ⊆ canonicalPhysicalRegion data hclean howner := by
  intro x hx
  rw [data.zeroFibre_eq_iUnion] at hx
  rcases Set.mem_iUnion.1 hx with ⟨alpha, hx_alpha⟩
  exact mem_canonicalPhysicalRegion_of_mem_stratum data hclean howner alpha hx_alpha

/-- The preliminary raw-envelope nonescape condition.  It has no externally
supplied allocation, atlas, or posterior field.  This statement is retained
for geometric comparison only; integrated N2 arguments must use the stronger
countable-allocation predicate in `P2NSRSGlobalPhysicalCover`. -/
def HasCanonicalNearLevelNonescape
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data) : Prop :=
  ∃ level : ℝ, 0 < level ∧ ∀ x : NSRSAmbient d,
    ‖data.residual x‖ < level → x ∈ canonicalPhysicalRegion data hclean howner

/-- Outside the derived physical region, the literal residual has the global
barrier promised by the N2 nonescape condition. -/
theorem residual_norm_lower_bound_outside_canonicalPhysicalRegion
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    {x : NSRSAmbient d}
    (hx : x ∉ canonicalPhysicalRegion data hclean howner) :
    Classical.choose hnonescape ≤ ‖data.residual x‖ := by
  apply le_of_not_gt
  intro hsmall
  exact hx ((Classical.choose_spec hnonescape).2 x hsmall)

/-- The squared form is the exact version consumed by Gaussian likelihood
suppression. -/
theorem residual_sq_lower_bound_outside_canonicalPhysicalRegion
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    {x : NSRSAmbient d}
    (hx : x ∉ canonicalPhysicalRegion data hclean howner) :
    Classical.choose hnonescape ^ 2 ≤ ‖data.residual x‖ ^ 2 := by
  exact (sq_le_sq₀ (Classical.choose_spec hnonescape).1.le (norm_nonneg _)).mpr
    (residual_norm_lower_bound_outside_canonicalPhysicalRegion
      data hclean howner hnonescape hx)

end

end VPSP.P2NSRSCanonicalPhysicalRegion

#print axioms VPSP.P2NSRSCanonicalPhysicalRegion.zeroFibre_subset_canonicalPhysicalRegion
#print axioms VPSP.P2NSRSCanonicalPhysicalRegion.residual_norm_lower_bound_outside_canonicalPhysicalRegion
#print axioms VPSP.P2NSRSCanonicalPhysicalRegion.residual_sq_lower_bound_outside_canonicalPhysicalRegion
