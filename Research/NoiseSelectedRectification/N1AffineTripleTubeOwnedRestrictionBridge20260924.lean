import Research.NoiseSelectedRectification.N1AffineCountableCorePhysicalTubeCover20260924
import Research.NoiseSelectedRectification.N1AffineAEOwnedCoverAssembly20260924
import Research.NoiseSelectedRectification.N1AffineAllChildLiveMeasureCOV20260924
import Research.NoiseSelectedRectification.G2_2AffineExplicitRawCoordinateBridge20260924

/-!
# Triple physical tubes: ownership and the exact restriction boundary

This second-stage module compares the countable triple-indexed physical-tube
family with the pair-indexed a.e.-ownership interface.  The triple is encoded
losslessly as a pair, least-index ownership is performed on the literal tube
candidates, and the resulting corrected component is kept as the corrected
tube measure restricted to the literal owned cell.

The full-cell equality required by the older global caller is deliberately
not asserted.  It fails immediately at every inactive triple: its candidate
and owned cell are empty, while every `AffineAlignedNormalTubeCOVData.cell`
has positive radius and is nonempty.  At active overlapping triples the
remaining condition is exactly that the corrected measure gives zero mass to
the part removed by ownership.
-/

namespace VPSP.N1AffineTripleTubeOwnedRestrictionBridge20260924

open Filter Set Topology MeasureTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineJointCanonicalChildBridge20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSelectedGlobalCoordinateRectangle20260924
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.N1AffinePairSpecificRelativeInteriorCentres20260924
open VPSP.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924
open VPSP.N1AffinePairIndexedC1CoverAwareRepartition20260924
open VPSP.N1AffineAEOwnedCoverAssembly20260924
open VPSP.N1AffineCountableCorePhysicalTubeCover20260924
open VPSP.N1AffineAllChildLiveMeasureCOV20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane
abbrev PairIndex := ℕ × ℕ

/-- Lossless pair encoding of `(old row, child, local number)`. -/
def encodeAffineCoreTubeTriple (t : AffineCoreTubeTripleIndex) : PairIndex :=
  (Nat.pair t.1.1 t.1.2, t.2)

/-- Literal inverse of `encodeAffineCoreTubeTriple`. -/
def decodeAffineCoreTubePair (p : PairIndex) : AffineCoreTubeTripleIndex :=
  (Nat.unpair p.1, p.2)

@[simp] theorem decode_encodeAffineCoreTubeTriple
    (t : AffineCoreTubeTripleIndex) :
    decodeAffineCoreTubePair (encodeAffineCoreTubeTriple t) = t := by
  simp [decodeAffineCoreTubePair, encodeAffineCoreTubeTriple]

@[simp] theorem encode_decodeAffineCoreTubePair (p : PairIndex) :
    encodeAffineCoreTubeTriple (decodeAffineCoreTubePair p) = p := by
  simp [decodeAffineCoreTubePair, encodeAffineCoreTubeTriple]

/-- The unchanged triple tube candidate, presented on the pair index expected
by the generic ownership API. -/
def affineCoreTubePairCandidate
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    (p : PairIndex) : Set Plane :=
  affineCoreTubeTripleCandidate (A := A) (hnonescape := hnonescape)
    (hne := hne) (decodeAffineCoreTubePair p)

@[simp] theorem affineCoreTubePairCandidate_encode
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    (t : AffineCoreTubeTripleIndex) :
    affineCoreTubePairCandidate (A := A) (hnonescape := hnonescape)
        (hne := hne) (encodeAffineCoreTubeTriple t) =
      affineCoreTubeTripleCandidate (A := A) (hnonescape := hnonescape)
        (hne := hne) t := by
  simp [affineCoreTubePairCandidate]

/-- Least-index ownership on the literal triple candidates. -/
def affineCoreTubeOwnedCell
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    (p : PairIndex) : Set Plane :=
  pairOwnedC1Cell
    (affineCoreTubePairCandidate (A := A) (hnonescape := hnonescape) (hne := hne)) p

theorem measurableSet_affineCoreTubeOwnedCell
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} (p : PairIndex) :
    MeasurableSet (affineCoreTubeOwnedCell (A := A)
      (hnonescape := hnonescape) (hne := hne) p) := by
  apply measurableSet_pairOwnedC1Cell
  intro i
  exact (isOpen_affineCoreTubeTripleCandidate
    (decodeAffineCoreTubePair i)).measurableSet

theorem pairwiseDisjoint_affineCoreTubeOwnedCell
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} :
    Pairwise (Function.onFun Disjoint
      (affineCoreTubeOwnedCell (A := A)
        (hnonescape := hnonescape) (hne := hne))) := by
  exact pairwiseDisjoint_pairOwnedC1Cell _

theorem iUnion_affineCoreTubeOwnedCell
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} :
    (⋃ p, affineCoreTubeOwnedCell (A := A)
        (hnonescape := hnonescape) (hne := hne) p) =
      ⋃ p, affineCoreTubePairCandidate (A := A)
        (hnonescape := hnonescape) (hne := hne) p := by
  exact iUnion_pairOwnedC1Cell _

/-- The literal child-independent live-COV view of an active triple.  No
field of the selected tube is changed. -/
def activeAffineCoreTubeCOVData
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} (p : ℕ × ℕ)
    (hp : (affineAnchoredCanonicalCoreCrossImage A hnonescape hne p).Nonempty)
    (n : ℕ) : AffineAlignedNormalTubeCOVData 0 :=
  affinePairAlignedNormalTubeCellToCOVData
    ((affinePairCountablePhysicalTubeCover p hp).tube n)

/-- On an active triple, the COV view's physical cell is definitionally the
same selected square as the encoded triple candidate. -/
theorem activeAffineCoreTubeCOVData_cell_eq_candidate
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} (p : ℕ × ℕ)
    (hp : (affineAnchoredCanonicalCoreCrossImage A hnonescape hne p).Nonempty)
    (n : ℕ) :
    (activeAffineCoreTubeCOVData p hp n).cell =
      affineCoreTubePairCandidate (A := A) (hnonescape := hnonescape)
        (hne := hne) (encodeAffineCoreTubeTriple (p, n)) := by
  rw [affineCoreTubePairCandidate_encode,
    affineCoreTubeTripleCandidate_eq_of_nonempty p hp n]
  rfl

/-- Thus the actual least-owned cell of every active triple lies in the
literal COV view from that triple. -/
theorem affineCoreTubeOwnedCell_subset_activeCOVData_cell
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} (p : ℕ × ℕ)
    (hp : (affineAnchoredCanonicalCoreCrossImage A hnonescape hne p).Nonempty)
    (n : ℕ) :
    affineCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
        (hne := hne) (encodeAffineCoreTubeTriple (p, n)) ⊆
      (activeAffineCoreTubeCOVData p hp n).cell := by
  rw [activeAffineCoreTubeCOVData_cell_eq_candidate p hp n]
  exact pairOwnedC1Cell_subset_candidate _ _

/-- The triple family already yields a genuine `PairIndexedC1AEOwnedCover`
of its own two-dimensional tube union.  `True` is used only to isolate the
set/measure ownership statement from the still separate analytic local COV. -/
def affineCoreTubeAEOwnedCover
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} (μ : Measure Plane) :
    PairIndexedC1AEOwnedCover Plane μ
      (⋃ p, affineCoreTubePairCandidate (A := A)
        (hnonescape := hnonescape) (hne := hne) p)
      (fun _ _ => True) where
  candidate := affineCoreTubePairCandidate
  cell := affineCoreTubeOwnedCell
  cell_measurable := measurableSet_affineCoreTubeOwnedCell
  cell_pairwise_disjoint := pairwiseDisjoint_affineCoreTubeOwnedCell
  cell_subset_candidate := pairOwnedC1Cell_subset_candidate _
  cell_subset_target := fun p =>
    (pairOwnedC1Cell_subset_candidate _ p).trans (Set.subset_iUnion _ p)
  ae_target_mem_cell := by
    filter_upwards with x hx
    rw [iUnion_affineCoreTubeOwnedCell]
    exact hx
  termwise_localCOV := fun _ => trivial

/-- Every child-independent COV view has a nonempty physical cell because
its stored common window has positive square radius. -/
theorem affineAlignedNormalTubeCOVData_cell_nonempty {q : ℕ}
    (P : AffineAlignedNormalTubeCOVData q) : P.cell.Nonempty := by
  refine ⟨(P.R.A.allocation.anchored.center 0 : Plane), ?_⟩
  change affineSheetGlobalProductCoordinate
      (P.R.A.allocation.anchored.center 0 : Plane) ∈
    affineCoordinateSquare
      (affineSheetGlobalProductCoordinate
        (P.R.A.allocation.anchored.center 0 : Plane)) P.squareRadius
  constructor <;> constructor <;>
    linarith [P.window.criterion.square_radius_pos]

/-- An inactive triple has an empty owned cell. -/
theorem affineCoreTubeOwnedCell_encode_eq_empty_of_inactive
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    (t : AffineCoreTubeTripleIndex)
    (ht : ¬(affineAnchoredCanonicalCoreCrossImage A hnonescape hne t.1).Nonempty) :
    affineCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
      (hne := hne) (encodeAffineCoreTubeTriple t) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hcandidate := pairOwnedC1Cell_subset_candidate
    (affineCoreTubePairCandidate (A := A)
      (hnonescape := hnonescape) (hne := hne))
    (encodeAffineCoreTubeTriple t) hx
  rw [affineCoreTubePairCandidate_encode] at hcandidate
  simp [affineCoreTubeTripleCandidate, ht] at hcandidate

/-- Exact obstruction to the old caller's full-cell `hcell`: at any inactive
triple the owned cell is empty, whereas a live COV view's cell is nonempty. -/
theorem inactive_triple_not_full_live_cell
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    (t : AffineCoreTubeTripleIndex)
    (ht : ¬(affineAnchoredCanonicalCoreCrossImage A hnonescape hne t.1).Nonempty)
    {q : ℕ} (P : AffineAlignedNormalTubeCOVData q) :
    affineCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
        (hne := hne) (encodeAffineCoreTubeTriple t) ≠ P.cell := by
  intro h
  have hnonempty := affineAlignedNormalTubeCOVData_cell_nonempty P
  rw [← h, affineCoreTubeOwnedCell_encode_eq_empty_of_inactive t ht] at hnonempty
  rcases hnonempty with ⟨x, hx⟩
  exact hx

/-- The strongest literal source component supplied after ownership: the
corrected physical measure of a view restricted to the actual owned cell. -/
def affineOwnedCorrectedRestriction
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} {q : ℕ}
    (P : PairIndex → AffineAlignedNormalTubeCOVData q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (p : PairIndex) : Measure Plane :=
  ((P p).correctedExplicitCellMeasure prior epsilon).restrict
    (affineCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
      (hne := hne) p)

/-- A typed family of the exact post-ownership components.  The subset field
audits that every owned support lies in the view whose density it uses; no
equality with the full positive-radius view cell is requested. -/
structure AffineTripleOwnedCorrectedRestrictionFamily
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} (q : ℕ)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) where
  view : PairIndex → AffineAlignedNormalTubeCOVData q
  owned_subset_view_cell : ∀ p,
    affineCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
      (hne := hne) p ⊆ (view p).cell
  component : PairIndex → Measure Plane
  component_eq : ∀ p, component p =
    affineOwnedCorrectedRestriction (A := A) (hnonescape := hnonescape)
      (hne := hne) view prior epsilon p

/-- Canonical construction of the owned corrected family once the literal
owned-cell/view-cell containment has been checked. -/
def affineTripleOwnedCorrectedRestrictionFamily
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} {q : ℕ}
    (P : PairIndex → AffineAlignedNormalTubeCOVData q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ)
    (hsubset : ∀ p, affineCoreTubeOwnedCell (A := A)
      (hnonescape := hnonescape) (hne := hne) p ⊆ (P p).cell) :
    AffineTripleOwnedCorrectedRestrictionFamily (A := A)
      (hnonescape := hnonescape) (hne := hne) q prior epsilon where
  view := P
  owned_subset_view_cell := hsubset
  component := affineOwnedCorrectedRestriction P prior epsilon
  component_eq := fun _ => rfl

theorem affineOwnedCorrectedRestriction_compl
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} {q : ℕ}
    (P : PairIndex → AffineAlignedNormalTubeCOVData q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (p : PairIndex) :
    affineOwnedCorrectedRestriction (A := A) (hnonescape := hnonescape)
        (hne := hne) P prior epsilon p
      (affineCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
        (hne := hne) p)ᶜ = 0 := by
  rw [affineOwnedCorrectedRestriction,
    Measure.restrict_apply
      (measurableSet_affineCoreTubeOwnedCell p).compl]
  simp

/-- Exact middleware needed to upgrade an owned corrected restriction back
to the old caller's full corrected-cell component.  Its hypothesis is the
precise missing zero-loss statement after ownership. -/
theorem affineOwnedCorrectedRestriction_eq_full_of_ae_mem
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} {q : ℕ}
    (P : PairIndex → AffineAlignedNormalTubeCOVData q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (p : PairIndex)
    (hzeroLoss : ∀ᵐ x ∂((P p).correctedExplicitCellMeasure prior epsilon),
      x ∈ affineCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
        (hne := hne) p) :
    affineOwnedCorrectedRestriction (A := A) (hnonescape := hnonescape)
        (hne := hne) P prior epsilon p =
      (P p).correctedExplicitCellMeasure prior epsilon := by
  exact Measure.restrict_eq_self_of_ae_mem hzeroLoss

end
end VPSP.N1AffineTripleTubeOwnedRestrictionBridge20260924

#print axioms VPSP.N1AffineTripleTubeOwnedRestrictionBridge20260924.iUnion_affineCoreTubeOwnedCell
#print axioms VPSP.N1AffineTripleTubeOwnedRestrictionBridge20260924.inactive_triple_not_full_live_cell
#print axioms VPSP.N1AffineTripleTubeOwnedRestrictionBridge20260924.affineOwnedCorrectedRestriction_eq_full_of_ae_mem
