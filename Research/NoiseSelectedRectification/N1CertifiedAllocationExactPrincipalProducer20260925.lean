import Research.NoiseSelectedRectification.N1CertifiedAllocationFiniteNoiseReassembly20260925
import Research.NoiseSelectedRectification.P2ActualWeightedSliceArea

/-!
# Exact principal-charge producer on a certified allocation

`CertifiedRadiusAnchoredSliceAllocation` retains the literal tangent and
ambient cells, but its type erases the owner label and the weighted area
identity used when the cells were constructed.  This file records precisely
those two pieces of typed middleware and proves the missing same-allocation
cell inequality.  In particular, no cell is charged to an entire stratum.
-/

namespace VPSP.N1CertifiedAllocationExactPrincipalProducer20260925

open Filter MeasureTheory Set Metric Topology
open scoped ENNReal BigOperators
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.P2ActualInverseTangentJacobian VPSP.P2ActualTangentSliceArea
open VPSP.P2ActualWeightedSliceArea
open VPSP.P2NSRSIntrinsicGqBudget
open VPSP.N1CertifiedRadiusAnchoredAllocation20260925
open VPSP.N1GeneralFixedSliceRefinedSubcellArea20260925
open VPSP.G1_2ZeroFibreAnchoredSliceAllocation20260923
open VPSP.G1_2RefinedSourceWindowCover20260921
open VPSP.G1_2RefinedSourceWindowCountableAllocation20260921
open VPSP.G1_2JointRefinementPreimageMeasurability20260924
open VPSP.N1GenericActualZeroSliceGqCharge20260925
open VPSP.N1CertifiedAllocationFiniteNoiseReassembly20260925

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- The information erased by the bare allocation type but needed for the
literal same-cell intrinsic charge.  The weighted equality refers to the
exact tangent cell and its exact ambient zero-fibre image. -/
structure HasExactOwnedPrincipalCells
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (stratumDim : ι → ℕ)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (owner : ℕ → ι) : Prop where
  cell_owned : ∀ i,
    A.anchored.ambientCell i ∩ data.zeroFibre ⊆ data.stratum (owner i)
  dimension_eq : ∀ i, stratumDim (owner i) = Module.finrank ℝ
    (fderiv ℝ (derivativeRangeResidual data.forward
      (A.anchored.center i : NSRSAmbient d))
      (A.anchored.center i : NSRSAmbient d)).toLinearMap.ker
  weighted_area : ∀ i (w : NSRSAmbient d → ℝ≥0∞), Measurable w →
    (∫⁻ z in A.anchored.ambientCell i ∩ data.zeroFibre, w z
      ∂Measure.euclideanHausdorffMeasure (stratumDim (owner i))) =
    ∫⁻ t in A.anchored.tangentCell i,
      ENNReal.ofReal (normalGramFactor (actualTangentMap data hclean
        (A.anchored.center i : NSRSAmbient d)
        ((euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num))
          (A.anchored.center i : NSRSAmbient d)
          (A.anchored.center i : NSRSAmbient d)).fst, t))) *
        w (actualZeroSlice data hclean
          (A.anchored.center i : NSRSAmbient d) t)
      ∂Measure.euclideanHausdorffMeasure (stratumDim (owner i))

/-- The exact principal charge on a certified tangent cell is bounded by the
restriction of the single promoted intrinsic measure to the corresponding
literal ambient cell. -/
theorem allocatedPrincipalCharge_le_allocatedGqCharge
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (stratumDim : ι → ℕ)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (owner : ℕ → ι)
    (hexact : HasExactOwnedPrincipalCells data hclean stratumDim A owner)
    (i : ℕ) :
    allocatedPrincipalCharge data hclean stratumDim A owner i ≤
      allocatedGqCharge q data hclean stratumDim A i := by
  let x : NSRSAmbient d := A.anchored.center i
  let principal : NSRSAmbient d → ℝ := fun z =>
    data.gaussianWeight z / data.normalGram z
  let w : NSRSAmbient d → ℝ≥0∞ := fun z => ENNReal.ofReal (principal z)
  have hgram : Measurable data.normalGram := by
    unfold NSRSFibreSkeleton.normalGram
    exact VPSP.P2NSRSPivotNormalScale.measurable_normalGramFactor_rankSelectedNormalRestriction
      data.forward hclean.1
  have hprincipal : Measurable principal :=
    (VPSP.P2NSRSClosedGridTaylor.measurable_gaussianWeight data).div hgram
  have hw : Measurable w := hprincipal.ennreal_ofReal
  have hweighted := hexact.weighted_area i w hw
  have hzero : MeasurableSet data.zeroFibre := by
    rw [data.zeroFibre_eq_iUnion]
    exact MeasurableSet.iUnion fun alpha => data.stratum_measurable alpha
  have hcell : MeasurableSet (A.anchored.ambientCell i ∩ data.zeroFibre) :=
    (A.anchored.ambient_measurable i).inter hzero
  have hpoint : ∀ z ∈ A.anchored.ambientCell i ∩ data.zeroFibre,
      w z ≤ ENNReal.ofReal
        (VPSP.P2NSRSClosedGridTaylor.closedGridDerivedIntrinsicGqIntegrand
          q data hclean.1 z) := by
    intro z hz
    exact ENNReal.ofReal_le_ofReal
      (VPSP.G2_2LocalIntrinsicGqDensityFloor20260923.gaussian_div_normalGram_le_closedGridDerivedIntrinsicGqIntegrand
        q data hclean.1 z
          (VPSP.P2NSRSNormalGramBase.normalGram_pos_on_stratum
            data (owner i) (hexact.cell_owned i hz)))
  have hprincipal_eq :
      allocatedPrincipalCharge data hclean stratumDim A owner i =
        ∫⁻ z in A.anchored.ambientCell i ∩ data.zeroFibre, w z
          ∂Measure.euclideanHausdorffMeasure (stratumDim (owner i)) := by
    rw [hweighted]
    rfl
  rw [hprincipal_eq]
  calc
    (∫⁻ z in A.anchored.ambientCell i ∩ data.zeroFibre, w z
        ∂Measure.euclideanHausdorffMeasure (stratumDim (owner i))) ≤
      ∫⁻ z in A.anchored.ambientCell i ∩ data.zeroFibre,
        ENNReal.ofReal
          (VPSP.P2NSRSClosedGridTaylor.closedGridDerivedIntrinsicGqIntegrand
            q data hclean.1 z)
        ∂Measure.euclideanHausdorffMeasure (stratumDim (owner i)) := by
      apply setLIntegral_mono
        (VPSP.P2NSRSIntrinsicGqBudget.measurable_closedGridIntrinsicGqBudgetIntegrand
          q data hclean.1)
      exact hpoint
    _ = closedGridIntrinsicGqStratumMeasure q data hclean.1 stratumDim (owner i)
        (A.anchored.ambientCell i ∩ data.zeroFibre) := by
      unfold closedGridIntrinsicGqStratumMeasure
      rw [withDensity_apply _ hcell, Measure.restrict_restrict hcell,
        inter_eq_left.mpr (hexact.cell_owned i)]
    _ ≤ intrinsicGqMeasure q data hclean stratumDim
        (A.anchored.ambientCell i ∩ data.zeroFibre) := by
      unfold intrinsicGqMeasure
      rw [Measure.sum_apply _ hcell]
      exact ENNReal.le_tsum (owner i)
    _ = allocatedGqCharge q data hclean stratumDim A i := rfl

/-- The middleware supplies the complete local premise expected by the
same-allocation reassembly consumer. -/
theorem all_allocatedPrincipalCharge_le_allocatedGqCharge
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (stratumDim : ι → ℕ)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (owner : ℕ → ι)
    (hexact : HasExactOwnedPrincipalCells data hclean stratumDim A owner) :
    ∀ i, allocatedPrincipalCharge data hclean stratumDim A owner i ≤
      allocatedGqCharge q data hclean stratumDim A i :=
  fun i => allocatedPrincipalCharge_le_allocatedGqCharge
    q data hclean stratumDim A owner hexact i

/-- A dimension assignment is compatible with the literal zero-fibre
stratification when it agrees with the derivative-kernel dimension at every
point of every stratum. -/
def HasZeroFibreStratumDimensions
    (data : NSRSFibreSkeleton d m ι) (stratumDim : ι → ℕ) : Prop :=
  ∀ alpha x, x ∈ data.stratum alpha → stratumDim alpha = Module.finrank ℝ
    (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker

/-- The anchored allocation can be constructed with a radius simultaneously
small enough for the refined area certificate and the weighted area formula.
Consequently its exact owner middleware is produced rather than postulated. -/
theorem exists_certifiedAllocation_with_exactOwnedPrincipalCells
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hne : data.zeroFibre.Nonempty) (stratumDim : ι → ℕ)
    (hdim : HasZeroFibreStratumDimensions data stratumDim) :
    ∃ (A : CertifiedRadiusAnchoredSliceAllocation data hclean) (owner : ℕ → ι),
      HasExactOwnedPrincipalCells data hclean stratumDim A owner := by
  classical
  have hstratum : ∀ z : data.zeroFibre, ∃ alpha : ι,
      (z : NSRSAmbient d) ∈ data.stratum alpha := by
    intro z
    rw [← Set.mem_iUnion]
    rw [← data.zeroFibre_eq_iUnion]
    exact z.property
  choose alpha halpha using hstratum
  choose rA hrA _ _ harea using fun z =>
    exists_actualZeroSlice_all_measurable_subcells_area_certificate
      data hclean howner (alpha z) (halpha z)
  choose rW hrW hweighted using fun z : data.zeroFibre =>
    exists_owned_actualZeroSlice_weighted_area data hclean (z : NSRSAmbient d)
      howner (alpha z) (halpha z)
  let R : data.zeroFibre → ℝ := fun z => min (rA z) (rW z)
  have hR : ∀ z, 0 < R z := fun z => lt_min (hrA z) (hrW z)
  choose eps heps himage using fun z =>
    exists_owned_ambient_ball_zeroFibre_subset_actualZeroSlice_radius
      data hclean howner (alpha z) (halpha z) (R z) (hR z)
  let commonWindow : data.zeroFibre → Set (NSRSAmbient d) := fun z => ball z (eps z)
  have hopen : ∀ z, IsOpen (commonWindow z) := fun _ => isOpen_ball
  have hmem : ∀ z, (z : NSRSAmbient d) ∈ commonWindow z :=
    fun z => mem_ball_self (heps z)
  obtain ⟨centers, _, hD, hdisjoint, hcover, hsub⟩ :=
    exists_enumerated_disjoint_refinedSourceWindow_cover_zeroFibre
      data hclean howner commonWindow hopen hmem hne
  let U : ℕ → Set (NSRSAmbient d) := fun i =>
    refinedSourceWindowNeighborhood data hclean howner commonWindow (centers i)
  let B : ℕ → Set (NSRSAmbient d) := fun i =>
    disjointifyCover U i ∩ data.zeroFibre
  have hzero : MeasurableSet data.zeroFibre := by
    rw [data.zeroFibre_eq_iUnion]
    exact MeasurableSet.iUnion fun beta => data.stratum_measurable beta
  have hB : ∀ i, MeasurableSet (B i) := fun i => (hD i).inter hzero
  let cell : (i : ℕ) → Set
      ((fderiv ℝ (derivativeRangeResidual data.forward (centers i))
        (centers i)).toLinearMap.ker) := fun i =>
    closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) (centers i) (centers i)).snd (R (centers i)) ∩
      (actualZeroSlice data hclean (centers i)) ⁻¹' B i
  have hcell : ∀ i, MeasurableSet (cell i) := by
    intro i
    apply measurableSet_inter_preimage_of_continuousOn
      _ isClosed_closedBall.measurableSet _
        ((harea (centers i) _
          (closedBall_subset_closedBall (min_le_left _ _))
          isClosed_closedBall.measurableSet).1) _ (hB i)
  have himageEq : ∀ i, actualZeroSlice data hclean (centers i) '' cell i = B i := by
    intro i
    apply Subset.antisymm
    · rintro y ⟨t, ht, rfl⟩
      exact ht.2
    · intro y hy
      have hyU : y ∈ U i := hsub i hy.1
      have hyball : y ∈ commonWindow (centers i) := hyU.2
      rcases himage (centers i) ⟨hyball, hy.2⟩ with ⟨t, htR, hty⟩
      refine ⟨t, ⟨htR, ?_⟩, hty⟩
      change actualZeroSlice data hclean (centers i) t ∈ B i
      simpa only [hty] using hy
  let anchored : ZeroFibreAnchoredSliceAllocation data hclean :=
    { center := centers
      ambientCell := disjointifyCover U
      tangentCell := cell
      ambient_measurable := hD
      ambient_pairwise_disjoint := hdisjoint
      zeroFibre_covered := hcover
      tangent_measurable := hcell
      slice_image_eq := by simpa only [B] using himageEq }
  let A : CertifiedRadiusAnchoredSliceAllocation data hclean :=
    { anchored := anchored
      radius := fun i => R (centers i)
      radius_pos := fun i => hR (centers i)
      tangent_subset := fun i _ ht => ht.1
      local_area := by
        intro i
        exact (harea (centers i) (cell i)
          (fun _ ht => by
            apply closedBall_subset_closedBall (min_le_left _ _)
            simpa only [R] using ht.1)
          (hcell i)).2.2.2.2.2 }
  refine ⟨A, fun i => alpha (centers i), ?_⟩
  refine
    { cell_owned := ?_
      dimension_eq := fun i => hdim _ _ (halpha (centers i))
      weighted_area := ?_ }
  · intro i y hy
    have hyB : y ∈ B i := by
      simpa only [A, anchored, B] using hy
    rw [← himageEq i] at hyB
    rcases hyB with ⟨t, ht, rfl⟩
    exact (hweighted (centers i) (cell i)
      (fun _ ht => by
        apply closedBall_subset_closedBall (min_le_right _ _)
        simpa only [R] using ht.1)
      (hcell i)).1 t ht
  · intro i w hw
    have heq := (hweighted (centers i) (cell i)
      (fun _ ht => by
        apply closedBall_subset_closedBall (min_le_right _ _)
        simpa only [R] using ht.1)
      (hcell i)).2.2 w hw
    simp only [A, anchored]
    rw [show disjointifyCover U i ∩ data.zeroFibre = B i by rfl, ← himageEq i]
    simpa only [hdim _ _ (halpha (centers i))] using heq

end
end VPSP.N1CertifiedAllocationExactPrincipalProducer20260925

#print axioms VPSP.N1CertifiedAllocationExactPrincipalProducer20260925.allocatedPrincipalCharge_le_allocatedGqCharge
#print axioms VPSP.N1CertifiedAllocationExactPrincipalProducer20260925.all_allocatedPrincipalCharge_le_allocatedGqCharge
#print axioms VPSP.N1CertifiedAllocationExactPrincipalProducer20260925.exists_certifiedAllocation_with_exactOwnedPrincipalCells
