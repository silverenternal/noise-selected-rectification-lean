import Research.NoiseSelectedRectification.P2NSRSPeriodicSheetExplicitOwnerMass

/-!
# Literal product saturation of the periodic sheet owner

This is a model-specific realization of the geometric hypothesis isolated in
`P2NSRSProductSaturatedSubcellCharge`.  The periodic sheet's displayed
normal/tangent coordinate is the coordinate swap `(x, y) |-> (y, x)`:
its actual owner is exactly one normal interval times one literal physical
base.  Every normal section is that same base (or empty), and every point of
the product has the unique ambient allocated sheet owner.

This does not identify the displayed swap coordinate with the abstract NSR-S
rank-selected inverse chart, so it is not an instance of the general charge
lemma's chart-level hypotheses.
-/

namespace VPSP.P2NSRSPeriodicSheetProductSaturation

open Set
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P2NSRSPeriodicSheetExplicitOwnerMass

noncomputable section

/-- The literal normal window of the periodic sheet owner. -/
def periodicSheetLiteralNormalWindow : Set ℝ :=
  Icc (-(1 / 2 : ℝ)) (1 / 2)

/-- The literal physical base of the noncompact periodic sheet. -/
def periodicSheetLiteralPhysicalBase : Set ℝ := Set.univ

/-- Normal-first product coordinate for the explicit sheet owner. -/
def periodicSheetNormalTangentCoordinate : ℝ × ℝ → ℝ × ℝ :=
  fun z => (z.2, z.1)

/-- The inverse displayed coordinate map back to the ambient owner. -/
def periodicSheetAmbientFromNormalTangent : ℝ × ℝ → ℝ × ℝ :=
  fun q => (q.2, q.1)

/-- The full normal-first coordinate domain of the actual sheet owner. -/
def periodicSheetNormalTangentOwnerDomain : Set (ℝ × ℝ) :=
  periodicSheetLiteralNormalWindow ×ˢ periodicSheetLiteralPhysicalBase

/-- In normal-first coordinates, the physical sheet tube is exactly the
literal product of its normal window and its physical base. -/
theorem periodicSheetTube_eq_normalTangentOwner_image :
    periodicSheetTube = periodicSheetAmbientFromNormalTangent ''
      periodicSheetNormalTangentOwnerDomain := by
  ext z
  constructor
  · intro hz
    refine ⟨(z.2, z.1), ?_, ?_⟩
    · exact ⟨hz.2, Set.mem_univ _⟩
    · rfl
  · rintro ⟨q, hq, rfl⟩
    exact ⟨Set.mem_univ _, hq.1⟩

/-- The displayed normal-first coordinate is inverse to the displayed
ambient map. -/
theorem periodicSheet_normalTangentCoordinate_leftInverse :
    Function.LeftInverse periodicSheetNormalTangentCoordinate
      periodicSheetAmbientFromNormalTangent := by
  intro q
  rfl

/-- A normal section of the actual product owner. -/
def periodicSheetLiteralTangentSection (a : ℝ) : Set ℝ :=
  {t | (a, t) ∈ periodicSheetNormalTangentOwnerDomain}

/-- A section at a normal coordinate in the window is exactly the literal
physical base. -/
theorem periodicSheetLiteralTangentSection_eq_physicalBase {a : ℝ}
    (ha : a ∈ periodicSheetLiteralNormalWindow) :
    periodicSheetLiteralTangentSection a = periodicSheetLiteralPhysicalBase := by
  ext t
  simp [periodicSheetLiteralTangentSection, periodicSheetNormalTangentOwnerDomain,
    periodicSheetLiteralPhysicalBase, ha]

/-- A section outside the normal window is empty. -/
theorem periodicSheetLiteralTangentSection_eq_empty_of_not_mem {a : ℝ}
    (ha : a ∉ periodicSheetLiteralNormalWindow) :
    periodicSheetLiteralTangentSection a = ∅ := by
  ext t
  simp [periodicSheetLiteralTangentSection, periodicSheetNormalTangentOwnerDomain,
    ha]

/-- This is the product-saturation conclusion needed for literal-base
charging: every selected normal section of the actual owner lies in the same
physical base. -/
theorem periodicSheetLiteralTangentSection_subset_physicalBase (a : ℝ) :
    periodicSheetLiteralTangentSection a ⊆ periodicSheetLiteralPhysicalBase := by
  intro t ht
  exact Set.mem_univ _

/-- The actual periodic allocation supplies a unique physical owner for every
point of the saturated normal-first product. -/
theorem existsUnique_periodicAllocatedOwner_of_mem_normalTangentOwnerDomain
    {q : ℝ × ℝ} (hq : q ∈ periodicSheetNormalTangentOwnerDomain) :
    ∃! i : ℕ, periodicSheetAmbientFromNormalTangent q ∈ periodicTubeCell 0 i := by
  apply existsUnique_periodicAllocatedOwner_of_mem_sheetTube
  exact ⟨Set.mem_univ _, hq.1⟩

end
end VPSP.P2NSRSPeriodicSheetProductSaturation

#print axioms VPSP.P2NSRSPeriodicSheetProductSaturation.periodicSheetTube_eq_normalTangentOwner_image
#print axioms VPSP.P2NSRSPeriodicSheetProductSaturation.periodicSheetLiteralTangentSection_eq_physicalBase
#print axioms VPSP.P2NSRSPeriodicSheetProductSaturation.periodicSheetLiteralTangentSection_eq_empty_of_not_mem
#print axioms VPSP.P2NSRSPeriodicSheetProductSaturation.periodicSheetLiteralTangentSection_subset_physicalBase
#print axioms VPSP.P2NSRSPeriodicSheetProductSaturation.existsUnique_periodicAllocatedOwner_of_mem_normalTangentOwnerDomain
