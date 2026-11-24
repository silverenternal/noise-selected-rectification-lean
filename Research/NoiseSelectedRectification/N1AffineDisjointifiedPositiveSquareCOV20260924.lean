import Research.NoiseSelectedRectification.N1AffineAllIndexPositiveSquareObstruction20260924
import Research.NoiseSelectedRectification.G2_2AffineC1AlignedFirstNormalTubeCell20260924

/-!
# COV retained by affine disjointified positive squares

Ambient ordered subtraction preserves Borelness, containment in the original
square, and hence the explicit global affine COV.  It also permits literal
restriction of a same-index area certificate.  It does not preserve a
nontrivial normal cylinder: for constant radius the encoded child `(0,1)` is
already completely removed by the earlier encoded child `(0,0)`.

The last definitions record the corresponding fibre-preserving design at the
coordinate level: disjointify only tangent bases and then multiply by one
fixed normal window.
-/

namespace VPSP.N1AffineDisjointifiedPositiveSquareCOV20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineContinuousJointRefinementInterface20260924
open VPSP.G1_2AffineJointCanonicalChildBridge20260924
open VPSP.G1_2AffineChildBoundaryRefinedAnchoredAllocation20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineExplicitRawCoordinateBridge20260924
open VPSP.G2_2AffineAmbientRawNormalTubeCOV20260924
open VPSP.G2_2AffineRawFrozenSeedBridge20260924
open VPSP.G2_2AffineGlobalFrozenRawRectangleCOV20260924
open VPSP.G2_2FrozenHaarGaussianDensityMatch20260923
open VPSP.G2_2AffineGlobalProductWithLpEquiv20260924
open VPSP.G2_2AffineSelectedSquareRawFrozenCOV20260924
open VPSP.G2_2AffineSameCrossImageAreaCertificate20260924
open VPSP.G2_2AffineC1AlignedFirstNormalTubeCell20260924
open VPSP.N1AffineAllIndexPositiveSquareObstruction20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- The literal product-coordinate representative of an arbitrary physical
cell under the explicit global affine inverse. -/
def affineGlobalCoordinateTrace (cell : Set Plane) : Set (ℝ × ℝ) :=
  affineSheetGlobalProductCoordinateInv ⁻¹' cell

theorem measurableSet_affineGlobalCoordinateTrace
    {cell : Set Plane} (hcell : MeasurableSet cell) :
    MeasurableSet (affineGlobalCoordinateTrace cell) :=
  hcell.preimage measurePreserving_affineSheetGlobalProductCoordinateInv.measurable

/-- The raw/frozen density identity restricts to every literal Borel physical
subcell, not only to a rectangle or square. -/
theorem affineGlobalCoordinateTrace_indicator
    (cell : Set Plane) (u : ℝ × ℝ) :
    cell.indicator affineExplicitRawDensity
        (affineSheetGlobalProductCoordinateInv u) =
      (affineGlobalCoordinateTrace cell).indicator
        (frozenHaarPulledProductDensity affineGlobalProductWithLpEquiv
          (affineRawFrozenSeed affineGlobalProductWithLpEquiv)) u := by
  by_cases hu : affineSheetGlobalProductCoordinateInv u ∈ cell
  · have hu' : u ∈ affineGlobalCoordinateTrace cell := hu
    rw [indicator_of_mem hu]
    rw [indicator_of_mem hu']
    exact (frozenGlobalSeed_eq_affineCoupledDensity u).symm
  · have hu' : u ∉ affineGlobalCoordinateTrace cell := hu
    rw [indicator_of_notMem hu]
    rw [indicator_of_notMem hu']

/-- Exact explicit global affine COV on an arbitrary Borel physical subcell.
The physical cell and its coordinate trace are definitionally paired. -/
theorem lintegral_frozenSeed_affineGlobalCoordinateTrace_eq_ambientRaw
    (cell : Set Plane) (hcell : MeasurableSet cell) :
    ∫⁻ u in affineGlobalCoordinateTrace cell,
      frozenHaarPulledProductDensity affineGlobalProductWithLpEquiv
        (affineRawFrozenSeed affineGlobalProductWithLpEquiv) u ∂
          ((volume : Measure ℝ).prod volume) =
    ∫⁻ z in cell, affineExplicitRawDensity z ∂volume := by
  have htrace := measurableSet_affineGlobalCoordinateTrace hcell
  have hcomp := measurePreserving_affineSheetGlobalProductCoordinateInv.lintegral_comp
    (measurable_affineExplicitRawDensity.indicator hcell)
  rw [← lintegral_indicator hcell, ← hcomp, ← lintegral_indicator htrace]
  apply lintegral_congr
  intro u
  exact (affineGlobalCoordinateTrace_indicator cell u).symm

/-- The ordered-disjoint physical cell inherits an exact global affine COV
without changing its physical set or density. -/
theorem lintegral_disjointifiedPositiveSquare_coordinateTrace_eq_ambientRaw
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (radius : ℕ → ℝ) (n : ℕ) :
    ∫⁻ u in affineGlobalCoordinateTrace
        (affineChildBoundaryDisjointifiedPositiveSquare A hnonescape hne radius n),
      frozenHaarPulledProductDensity affineGlobalProductWithLpEquiv
        (affineRawFrozenSeed affineGlobalProductWithLpEquiv) u ∂
          ((volume : Measure ℝ).prod volume) =
    ∫⁻ z in affineChildBoundaryDisjointifiedPositiveSquare
        A hnonescape hne radius n, affineExplicitRawDensity z ∂volume :=
  lintegral_frozenSeed_affineGlobalCoordinateTrace_eq_ambientRaw _
    (measurableSet_affineChildBoundaryDisjointifiedPositiveSquare
      A hnonescape hne radius n)

/-- Restriction to the disjoint owner can only decrease the nonnegative raw
density integral on the same-index parent square. -/
theorem lintegral_disjointifiedPositiveSquare_le_parentSquare
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (radius : ℕ → ℝ) (n : ℕ) :
    ∫⁻ z in affineChildBoundaryDisjointifiedPositiveSquare
        A hnonescape hne radius n, affineExplicitRawDensity z ∂volume ≤
      ∫⁻ z in affineChildBoundaryPositiveSquare
        A hnonescape hne radius n, affineExplicitRawDensity z ∂volume :=
  lintegral_mono_set
    (affineChildBoundaryDisjointifiedPositiveSquare_subset
      A hnonescape hne radius n)

/-- Finiteness of the same-index parent raw integral descends to its ordered
disjoint owner. -/
theorem lintegral_disjointifiedPositiveSquare_ne_top
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (radius : ℕ → ℝ) (n : ℕ)
    (hfinite : ∫⁻ z in affineChildBoundaryPositiveSquare
        A hnonescape hne radius n, affineExplicitRawDensity z ∂volume ≠ ∞) :
    ∫⁻ z in affineChildBoundaryDisjointifiedPositiveSquare
        A hnonescape hne radius n, affineExplicitRawDensity z ∂volume ≠ ∞ := by
  exact ne_top_of_le_ne_top hfinite
    (lintegral_disjointifiedPositiveSquare_le_parentSquare
      A hnonescape hne radius n)

/-- Same-index base-footprint incidence is monotone under ordered physical
subtraction.  The allocation, centre and indices are unchanged. -/
theorem disjointifiedPositiveSquare_baseFootprint_subset_jointCell
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (radius : ℕ → ℝ) (n k : ℕ)
    (hparent : affineBaseFootprint
        (affineChildBoundaryRefinedAllocation A hnonescape hne)
        (affineChildBoundaryPositiveSquare A hnonescape hne radius n) n ⊆
      affineJointCell (affineChildBoundaryRefinedAllocation A hnonescape hne)
        (affineCanonicalChild hnonescape hne) n k) :
    affineBaseFootprint (affineChildBoundaryRefinedAllocation A hnonescape hne)
        (affineChildBoundaryDisjointifiedPositiveSquare A hnonescape hne radius n) n ⊆
      affineJointCell (affineChildBoundaryRefinedAllocation A hnonescape hne)
        (affineCanonicalChild hnonescape hne) n k :=
  (affineBaseFootprint_mono (affineChildBoundaryRefinedAllocation A hnonescape hne)
    (affineChildBoundaryDisjointifiedPositiveSquare_subset
      A hnonescape hne radius n)).trans hparent

/-- A literal same-index area certificate on the parent square restricts to
the ordered owner once measurability of the smaller literal footprint is
available. -/
theorem AffineSameCrossImageAreaCertificate.toDisjointifiedPositiveSquare
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (radius : ℕ → ℝ) (n k : ℕ)
    (C : AffineSameCrossImageAreaCertificate
      (affineChildBoundaryRefinedAllocation A hnonescape hne) hnonescape hne
      (affineChildBoundaryPositiveSquare A hnonescape hne radius n) n k)
    (hmeas : MeasurableSet (affineBaseFootprint
      (affineChildBoundaryRefinedAllocation A hnonescape hne)
      (affineChildBoundaryDisjointifiedPositiveSquare A hnonescape hne radius n) n)) :
    AffineSameCrossImageAreaCertificate
      (affineChildBoundaryRefinedAllocation A hnonescape hne) hnonescape hne
      (affineChildBoundaryDisjointifiedPositiveSquare A hnonescape hne radius n) n k :=
  VPSP.G2_2AffineC1AlignedFirstNormalTubeCell20260924.AffineSameCrossImageAreaCertificate.mono C
    (affineChildBoundaryDisjointifiedPositiveSquare_subset
      A hnonescape hne radius n) hmeas

/-- With constant radius, the first two encoded children have the same parent
square because both decode to old anchored index zero. -/
theorem constantRadius_parentSquare_pair_zero_zero_eq_pair_zero_one
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (r : ℝ) :
    affineChildBoundaryPositiveSquare A hnonescape hne (fun _ => r) (Nat.pair 0 0) =
      affineChildBoundaryPositiveSquare A hnonescape hne (fun _ => r) (Nat.pair 0 1) := by
  simp [affineChildBoundaryPositiveSquare,
    affineChildBoundaryRefinedAllocation, affineChildBoundaryRefinedFloor,
    affineChildBoundaryRefinedAnchored, affineChildBoundaryIndex]

/-- Exact loss of a nontrivial tube under ambient ordered subtraction: the
encoded `(0,1)` constant-radius square is empty because the identical encoded
`(0,0)` square occurs earlier. -/
theorem constantRadius_disjointifiedPositiveSquare_pair_zero_one_eq_empty
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (r : ℝ) :
    affineChildBoundaryDisjointifiedPositiveSquare A hnonescape hne
      (fun _ => r) (Nat.pair 0 1) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  have hlt : Nat.pair 0 0 < Nat.pair 0 1 := by norm_num [Nat.pair]
  exact hz.2 (Set.mem_iUnion.2 ⟨Nat.pair 0 0, Set.mem_iUnion.2
    ⟨Finset.mem_range.mpr hlt,
      (constantRadius_parentSquare_pair_zero_zero_eq_pair_zero_one
        A hnonescape hne r) ▸ hz.1⟩⟩)

/-- Fibre-preserving ordered ownership at the coordinate level: subtract
overlaps only between tangent bases and retain the whole fixed normal window. -/
def fibrewiseDisjointifiedCoordinateCell {N T : Type*}
    (normalWindow : Set N) (base : ℕ → Set T) (n : ℕ) : Set (N × T) :=
  normalWindow ×ˢ disjointifyCover base n

theorem pairwiseDisjoint_fibrewiseDisjointifiedCoordinateCell
    {N T : Type*} (normalWindow : Set N) (base : ℕ → Set T) :
    Pairwise (Function.onFun Disjoint
      (fibrewiseDisjointifiedCoordinateCell normalWindow base)) := by
  intro n m hnm
  exact Set.disjoint_left.mpr fun _ hn hm =>
    Set.disjoint_left.mp (pairwiseDisjoint_disjointifyCover base hnm) hn.2 hm.2

theorem measurableSet_fibrewiseDisjointifiedCoordinateCell
    {N T : Type*} [MeasurableSpace N] [MeasurableSpace T]
    {normalWindow : Set N} (hwindow : MeasurableSet normalWindow)
    (base : ℕ → Set T) (hbase : ∀ n, MeasurableSet (base n)) (n : ℕ) :
    MeasurableSet (fibrewiseDisjointifiedCoordinateCell normalWindow base n) :=
  hwindow.prod (measurableSet_disjointifyCover base hbase n)

theorem iUnion_fibrewiseDisjointifiedCoordinateCell
    {N T : Type*} (normalWindow : Set N) (base : ℕ → Set T) :
    (⋃ n, fibrewiseDisjointifiedCoordinateCell normalWindow base n) =
      normalWindow ×ˢ (⋃ n, base n) := by
  ext p
  simp only [fibrewiseDisjointifiedCoordinateCell, mem_iUnion, mem_prod]
  constructor
  · rintro ⟨n, hn, ht⟩
    exact ⟨hn, ⟨n, ht.1⟩⟩
  · rintro ⟨hn, ht⟩
    have ht' : p.2 ∈ ⋃ n, base n := Set.mem_iUnion.2 ht
    rw [← iUnion_disjointifyCover_eq base] at ht'
    rcases Set.mem_iUnion.1 ht' with ⟨n, htn⟩
    exact ⟨n, hn, htn⟩

end
end VPSP.N1AffineDisjointifiedPositiveSquareCOV20260924

#print axioms VPSP.N1AffineDisjointifiedPositiveSquareCOV20260924.lintegral_disjointifiedPositiveSquare_coordinateTrace_eq_ambientRaw
#print axioms VPSP.N1AffineDisjointifiedPositiveSquareCOV20260924.disjointifiedPositiveSquare_baseFootprint_subset_jointCell
#print axioms VPSP.N1AffineDisjointifiedPositiveSquareCOV20260924.AffineSameCrossImageAreaCertificate.toDisjointifiedPositiveSquare
#print axioms VPSP.N1AffineDisjointifiedPositiveSquareCOV20260924.constantRadius_disjointifiedPositiveSquare_pair_zero_one_eq_empty
#print axioms VPSP.N1AffineDisjointifiedPositiveSquareCOV20260924.pairwiseDisjoint_fibrewiseDisjointifiedCoordinateCell
#print axioms VPSP.N1AffineDisjointifiedPositiveSquareCOV20260924.iUnion_fibrewiseDisjointifiedCoordinateCell
