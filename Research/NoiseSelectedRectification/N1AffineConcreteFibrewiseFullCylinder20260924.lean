import Research.NoiseSelectedRectification.N1AffineJointImageTangentBaseProducer20260924
import Research.NoiseSelectedRectification.N1AffineExplicitFibrewiseLocalMass20260924
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Concrete affine fibrewise full-cylinder composition

The pair-indexed real bases obtained from the literal affine cross-images are
encoded by `Nat.unpair` and inserted into the explicit fixed-centre physical
local-mass API.  The resulting natural-indexed cells are Borel and disjoint,
cover the pullback of the full fixed-normal-window cylinder, and satisfy a
same-cross-image local mass bound with coefficient exactly one.

The whole cylinder has finite coupled-Gaussian mass by a tangent Gaussian
envelope.  This argument never bounds it by `H¹` of the noncompact zero fibre.
-/

namespace VPSP.N1AffineConcreteFibrewiseFullCylinder20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineCrossIndexedOneTimeImageReassembly20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineCoupledNormalEnvelope20260923
open VPSP.G2_2AffineAmbientRawNormalTubeCOV20260924
open VPSP.N1AffineDisjointifiedPositiveSquareCOV20260924
open VPSP.N1AffineExplicitFibrewisePhysicalReassembly20260924
open VPSP.N1AffineUniformNormalConstant20260924
open VPSP.N1AffineExplicitFibrewiseLocalMass20260924
open VPSP.N1AffineJointImageTangentBaseProducer20260924
open VPSP.P2ProductSectionDomination

noncomputable section

abbrev PhysicalPlane := NSRSAmbient 2

/-- Natural encoding of the concrete pair-indexed tangent bases. -/
def affineEncodedJointImageTangentBase
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) : Set ℝ :=
  affineJointImageTangentBase A hnonescape hne (Nat.unpair n)

/-- The same natural index names the same decoded literal cross-image. -/
abbrev affineEncodedJointImage
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) : Set PhysicalPlane :=
  affineJointImage A hnonescape hne (Nat.unpair n)

theorem measurableSet_affineEncodedJointImageTangentBase
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    MeasurableSet (affineEncodedJointImageTangentBase A hnonescape hne n) :=
  measurableSet_affineJointImageTangentBase A hnonescape hne (Nat.unpair n)

theorem pairwiseDisjoint_affineEncodedJointImageTangentBase
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    Pairwise (Function.onFun Disjoint
      (affineEncodedJointImageTangentBase A hnonescape hne)) := by
  intro n m hnm
  apply pairwiseDisjoint_affineJointImageTangentBase A hnonescape hne
  intro hp
  apply hnm
  calc
    n = Nat.pair (Nat.unpair n).1 (Nat.unpair n).2 := (Nat.pair_unpair n).symm
    _ = Nat.pair (Nat.unpair m).1 (Nat.unpair m).2 := by rw [hp]
    _ = m := Nat.pair_unpair m

theorem iUnion_affineEncodedJointImageTangentBase_eq_univ
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    (⋃ n, affineEncodedJointImageTangentBase A hnonescape hne n) =
      (Set.univ : Set ℝ) := by
  rw [← iUnion_affineJointImageTangentBase_eq_univ A hnonescape hne]
  ext s
  constructor
  · rintro hs
    rcases Set.mem_iUnion.1 hs with ⟨n, hn⟩
    exact Set.mem_iUnion.2 ⟨Nat.unpair n, hn⟩
  · intro hs
    rcases Set.mem_iUnion.1 hs with ⟨p, hp⟩
    exact Set.mem_iUnion.2 ⟨Nat.pair p.1 p.2, by
      simpa [affineEncodedJointImageTangentBase] using hp⟩

/-- Ordered disjointification does nothing to an already pairwise-disjoint
natural-indexed family. -/
theorem disjointifyCover_eq_of_pairwise
    (base : ℕ → Set ℝ) (hpair : Pairwise (Function.onFun Disjoint base))
    (n : ℕ) : disjointifyCover base n = base n := by
  apply Set.Subset.antisymm
  · intro x hx
    exact hx.1
  · intro x hx
    refine ⟨hx, ?_⟩
    intro hprevious
    rcases Set.mem_iUnion.1 hprevious with ⟨m, hm⟩
    rcases Set.mem_iUnion.1 hm with ⟨hmlt, hxm⟩
    have hmn : m ≠ n := Nat.ne_of_lt (Finset.mem_range.mp hmlt)
    exact Set.disjoint_left.mp (hpair hmn) hxm hx

theorem disjointifyCover_affineEncodedJointImageTangentBase_eq
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    disjointifyCover (affineEncodedJointImageTangentBase A hnonescape hne) n =
      affineEncodedJointImageTangentBase A hnonescape hne n :=
  disjointifyCover_eq_of_pairwise _
    (pairwiseDisjoint_affineEncodedJointImageTangentBase A hnonescape hne) n

/-- Exact coefficient-one area identity at every encoded index. -/
theorem volume_disjointify_affineEncodedJointImageTangentBase_eq_H1
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    volume (disjointifyCover
      (affineEncodedJointImageTangentBase A hnonescape hne) n) =
      Measure.euclideanHausdorffMeasure 1
        (affineEncodedJointImage A hnonescape hne n) := by
  rw [disjointifyCover_affineEncodedJointImageTangentBase_eq]
  exact volume_affineJointImageTangentBase_eq_H1_jointImage
    A hnonescape hne (Nat.unpair n)

/-- The concrete natural-indexed physical owner at fixed explicit centre and
fixed normal radius. -/
def affineConcreteFibrewisePhysicalCell
    (q : affineSheetPlaneStratum ()) (R : ℝ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) : Set PhysicalPlane :=
  affineExplicitFibrewisePhysicalCell q (affineUniformNormalWindow R)
    (affineEncodedJointImageTangentBase A hnonescape hne) n

theorem measurableSet_affineConcreteFibrewisePhysicalCell
    (q : affineSheetPlaneStratum ()) (R : ℝ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    MeasurableSet (affineConcreteFibrewisePhysicalCell
      q R A hnonescape hne n) :=
  measurableSet_affineExplicitFibrewisePhysicalCell q measurableSet_Icc _
    (measurableSet_affineEncodedJointImageTangentBase A hnonescape hne) n

theorem pairwiseDisjoint_affineConcreteFibrewisePhysicalCell
    (q : affineSheetPlaneStratum ()) (R : ℝ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    Pairwise (Function.onFun Disjoint
      (affineConcreteFibrewisePhysicalCell q R A hnonescape hne)) :=
  pairwiseDisjoint_affineExplicitFibrewisePhysicalCell q
    (affineUniformNormalWindow R)
    (affineEncodedJointImageTangentBase A hnonescape hne)

/-- The concrete owners cover exactly the pullback of the complete fixed
normal window times the whole tangent axis. -/
theorem iUnion_affineConcreteFibrewisePhysicalCell_eq_fullCylinder
    (q : affineSheetPlaneStratum ()) (R : ℝ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    (⋃ n, affineConcreteFibrewisePhysicalCell q R A hnonescape hne n) =
      affineExplicitProductChart q ⁻¹'
        (affineUniformNormalWindow R ×ˢ (Set.univ : Set ℝ)) := by
  change (⋃ n, affineExplicitFibrewisePhysicalCell q
      (affineUniformNormalWindow R)
      (affineEncodedJointImageTangentBase A hnonescape hne) n) = _
  rw [iUnion_affineExplicitFibrewisePhysicalCell_eq_tube]
  unfold affineExplicitFibrewisePhysicalTube
  rw [iUnion_affineEncodedJointImageTangentBase_eq_univ A hnonescape hne]

/-- Every concrete owner satisfies the actual physical local mass estimate
with coefficient exactly one and the same decoded literal cross-image. -/
theorem lintegral_affineConcreteFibrewisePhysicalCell_le_uniformConstant_mul_sameCrossImage
    (q : affineSheetPlaneStratum ()) (R : ℝ) (hR : 0 ≤ R)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    (∫⁻ z in affineConcreteFibrewisePhysicalCell q R A hnonescape hne n,
      affineExplicitFibrewisePhysicalWeight q z ∂volume) ≤
      affineUniformNormalDeterminantConstant R *
        Measure.euclideanHausdorffMeasure 1
          (affineEncodedJointImage A hnonescape hne n) := by
  have h := lintegral_affineExplicitFibrewisePhysicalCell_le_uniformConstant_mul_sameCrossImage
    q R hR (affineEncodedJointImageTangentBase A hnonescape hne)
    (measurableSet_affineEncodedJointImageTangentBase A hnonescape hne)
    (affineEncodedJointImage A hnonescape hne) (fun _ => 1)
    (fun m => by simpa using
      (volume_disjointify_affineEncodedJointImageTangentBase_eq_H1
        A hnonescape hne m).le) n
  simpa [affineConcreteFibrewisePhysicalCell] using h

/-! ## Finite mass of the complete cylinder -/

def affineTangentGaussianEnvelope (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(t ^ 2)))

theorem measurable_affineTangentGaussianEnvelope :
    Measurable affineTangentGaussianEnvelope := by
  unfold affineTangentGaussianEnvelope
  fun_prop

theorem affineCoupledDensity_le_tangentGaussianEnvelope (a t : ℝ) :
    affineCoupledDensity a t ≤ affineTangentGaussianEnvelope t := by
  unfold affineCoupledDensity affineTangentGaussianEnvelope
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (a + t)]

theorem lintegral_affineTangentGaussianEnvelope_lt_top :
    (∫⁻ t : ℝ, affineTangentGaussianEnvelope t ∂volume) < ∞ := by
  have hInt : Integrable (fun t : ℝ => Real.exp (-(t ^ 2))) volume := by
    simpa only [neg_mul, one_mul] using
      (integrable_exp_neg_mul_sq (b := (1 : ℝ)) one_pos)
  have hnonneg : 0 ≤ᵐ[volume] fun t : ℝ => Real.exp (-(t ^ 2)) :=
    Filter.Eventually.of_forall fun t => (Real.exp_pos _).le
  exact (hasFiniteIntegral_iff_ofReal hnonneg).mp hInt.hasFiniteIntegral

theorem lintegral_affineCoupledDensity_fullCylinder_lt_top
    (R : ℝ) (_hR : 0 ≤ R) :
    (∫⁻ p in affineUniformNormalWindow R ×ˢ (Set.univ : Set ℝ),
      affineCoupledDensity p.1 p.2 ∂((volume : Measure ℝ).prod volume)) < ∞ := by
  have hbound :
      (∫⁻ p in affineUniformNormalWindow R ×ˢ (Set.univ : Set ℝ),
        affineCoupledDensity p.1 p.2 ∂((volume : Measure ℝ).prod volume)) ≤
      (∫⁻ _a in affineUniformNormalWindow R, (1 : ℝ≥0∞) ∂volume) *
        (∫⁻ t : ℝ, affineTangentGaussianEnvelope t ∂volume) := by
    simpa only [setLIntegral_univ] using
      (lintegral_sectionControlled_le_productEnvelope
        (affineUniformNormalWindow R ×ˢ (Set.univ : Set ℝ))
        (affineUniformNormalWindow R) (Set.univ : Set ℝ)
        measurableSet_Icc MeasurableSet.univ (by rfl)
        (fun p : ℝ × ℝ => affineCoupledDensity p.1 p.2)
        (fun _ : ℝ => (1 : ℝ≥0∞))
        affineTangentGaussianEnvelope
        (fun p _ => by
          rw [one_mul]
          exact affineCoupledDensity_le_tangentGaussianEnvelope p.1 p.2)
        measurable_const measurable_affineTangentGaussianEnvelope)
  refine lt_of_le_of_lt hbound (ENNReal.mul_lt_top ?_ lintegral_affineTangentGaussianEnvelope_lt_top)
  simp [affineUniformNormalWindow, Real.volume_Icc]

/-- Exact COV for the complete physical cylinder. -/
theorem lintegral_affineExplicitFibrewisePhysicalWeight_fullCylinder_eq_coordinate
    (q : affineSheetPlaneStratum ()) (R : ℝ) :
    (∫⁻ z in affineExplicitProductChart q ⁻¹'
        (affineUniformNormalWindow R ×ˢ (Set.univ : Set ℝ)),
      affineExplicitFibrewisePhysicalWeight q z ∂volume) =
      ∫⁻ p in affineUniformNormalWindow R ×ˢ (Set.univ : Set ℝ),
        affineCoupledDensity p.1 p.2 ∂((volume : Measure ℝ).prod volume) := by
  let C : Set (ℝ × ℝ) :=
    affineUniformNormalWindow R ×ˢ (Set.univ : Set ℝ)
  let P : Set PhysicalPlane := affineExplicitProductChart q ⁻¹' C
  have hC : MeasurableSet C := measurableSet_Icc.prod MeasurableSet.univ
  have hP : MeasurableSet P := hC.preimage
    (continuous_affineExplicitProductChart q).measurable
  have hcomp := (measurePreserving_affineExplicitProductChartInv q).lintegral_comp
    ((measurable_affineExplicitFibrewisePhysicalWeight q).indicator hP)
  rw [← lintegral_indicator hP, ← hcomp, ← lintegral_indicator hC]
  apply lintegral_congr
  intro p
  have hmem : affineExplicitProductChartInv q p ∈ P ↔ p ∈ C := by
    change affineExplicitProductChart q (affineExplicitProductChartInv q p) ∈ C ↔ _
    rw [affineExplicitProductChart_rightInverse q p]
  by_cases hp : p ∈ C
  · rw [indicator_of_mem hp, indicator_of_mem (hmem.mpr hp)]
    unfold affineExplicitFibrewisePhysicalWeight
    rw [affineExplicitProductChart_rightInverse q p]
  · have hnot : affineExplicitProductChartInv q p ∉ P := fun h => hp (hmem.mp h)
    rw [indicator_of_notMem hp, indicator_of_notMem hnot]

/-- The complete physical union has finite raw/coupled mass, proved from the
two-dimensional coupled Gaussian rather than infinite total zero-fibre area. -/
theorem lintegral_iUnion_affineConcreteFibrewisePhysicalCell_lt_top
    (q : affineSheetPlaneStratum ()) (R : ℝ) (hR : 0 ≤ R)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    (∫⁻ z in ⋃ n, affineConcreteFibrewisePhysicalCell q R A hnonescape hne n,
      affineExplicitFibrewisePhysicalWeight q z ∂volume) < ∞ := by
  rw [iUnion_affineConcreteFibrewisePhysicalCell_eq_fullCylinder]
  rw [lintegral_affineExplicitFibrewisePhysicalWeight_fullCylinder_eq_coordinate]
  exact lintegral_affineCoupledDensity_fullCylinder_lt_top R hR

end
end VPSP.N1AffineConcreteFibrewiseFullCylinder20260924

#print axioms VPSP.N1AffineConcreteFibrewiseFullCylinder20260924.volume_disjointify_affineEncodedJointImageTangentBase_eq_H1
#print axioms VPSP.N1AffineConcreteFibrewiseFullCylinder20260924.pairwiseDisjoint_affineConcreteFibrewisePhysicalCell
#print axioms VPSP.N1AffineConcreteFibrewiseFullCylinder20260924.iUnion_affineConcreteFibrewisePhysicalCell_eq_fullCylinder
#print axioms VPSP.N1AffineConcreteFibrewiseFullCylinder20260924.lintegral_affineConcreteFibrewisePhysicalCell_le_uniformConstant_mul_sameCrossImage
#print axioms VPSP.N1AffineConcreteFibrewiseFullCylinder20260924.lintegral_affineCoupledDensity_fullCylinder_lt_top
#print axioms VPSP.N1AffineConcreteFibrewiseFullCylinder20260924.lintegral_iUnion_affineConcreteFibrewisePhysicalCell_lt_top
