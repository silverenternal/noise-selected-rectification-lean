import Research.NoiseSelectedRectification.N1CertifiedAllocationFiniteNoiseGeometry20260925
import Research.NoiseSelectedRectification.N1EnergySafeRelativeNormalMultiplier20260925

/-!
# One exact, strengthened, energy-safe certified allocation

This constructor selects all local radii before running the countable
disjointification.  Hence exact weighted-area cells and strengthened
finite-noise geometry refer to literally the same allocation.
-/

namespace VPSP.N1JointEnergySafeCertifiedAllocation20260925

open Filter MeasureTheory Set Metric Topology
open scoped ENNReal
open VPSP.P1CleanStratumBorelPivotAtlas
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSCountableOwnershipCover VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2ActualTangentSliceArea VPSP.P2ActualWeightedSliceArea
open VPSP.G1_2ZeroFibreAnchoredSliceAllocation20260923
open VPSP.G1_2RefinedSourceWindowCover20260921
open VPSP.G1_2RefinedSourceWindowCountableAllocation20260921
open VPSP.G1_2JointRefinementPreimageMeasurability20260924
open VPSP.N1CertifiedRadiusAnchoredAllocation20260925
open VPSP.N1GeneralFixedSliceRefinedSubcellArea20260925
open VPSP.N1CertifiedAllocationExactPrincipalProducer20260925
open VPSP.N1CertifiedAllocationFiniteNoiseGeometry20260925
open VPSP.N1GenericRelativeNormalMultiplierClosure20260925
open VPSP.N1EnergySafeRelativeNormalMultiplier20260925

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- Numerical radius caps used by the centre-independent Gaussian-energy
comparison. -/
structure HasEnergySafeCertifiedRadii
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean) : Prop where
  radius_le_one : ∀ i, A.radius i ≤ 1
  radius_mul_centre_norm_add_one_le_one : ∀ i,
    A.radius i * (‖(A.anchored.center i : NSRSAmbient d)‖ + 1) ≤ 1

/-- The allocation-level data that retains the genuine physical-image
energy-safe geometry, rather than only a numerical coordinate-radius cap. -/
structure HasEnergySafeStrengthenedFiniteNoiseCells
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (owner : ℕ → ι) where
  centre_owned : ∀ i,
    (A.anchored.center i : NSRSAmbient d) ∈ data.stratum (owner i)
  pivot : ℕ → Finset (Fin m)
  centre_mem_pivot : ∀ i,
    (A.anchored.center i : NSRSAmbient d) ∈
      normalPivotCell data.forward (pivot i)
  energy_safe_geometry : ∀ i,
    HasEnergySafeStrengthenedInverseRectangleGeometry hclean
      (A.anchored.center i : NSRSAmbient d) (A.radius i)

/-- Forgetting the physical energy-safe ball gives the ordinary strengthened
geometry on the same allocation and radius. -/
def HasEnergySafeStrengthenedFiniteNoiseCells.toStrengthened
    {data : NSRSFibreSkeleton d m ι}
    {hclean : HasCleanStratumCompatibility data}
    {A : CertifiedRadiusAnchoredSliceAllocation data hclean}
    {owner : ℕ → ι}
    (h : HasEnergySafeStrengthenedFiniteNoiseCells data hclean A owner) :
    HasStrengthenedFiniteNoiseCells data hclean A owner :=
  { centre_owned := h.centre_owned
    pivot := h.pivot
    centre_mem_pivot := h.centre_mem_pivot
    strengthened_geometry := fun i =>
      hasStrengthenedGeometry_of_energySafe hclean
        (A.anchored.center i : NSRSAmbient d) (h.energy_safe_geometry i) }

/-- A single allocation simultaneously retains the exact principal-charge
area formula, strengthened inverse geometry, a valid pivot, and both
energy-safe radius inequalities. -/
theorem exists_jointEnergySafeCertifiedAllocation
    {mu : Measure (NSRSAmbient d)}
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (hne : data.zeroFibre.Nonempty) (stratumDim : ι → ℕ)
    (hdim : HasZeroFibreStratumDimensions data stratumDim) :
    ∃ (A : CertifiedRadiusAnchoredSliceAllocation data hclean) (owner : ℕ → ι)
      (_ : HasEnergySafeStrengthenedFiniteNoiseCells data hclean A owner)
      (_ : HasStrengthenedFiniteNoiseCells data hclean A owner),
      HasExactOwnedPrincipalCells data hclean stratumDim A owner ∧
      HasEnergySafeCertifiedRadii data hclean A := by
  classical
  have hstratum : ∀ z : data.zeroFibre, ∃ alpha : ι,
      (z : NSRSAmbient d) ∈ data.stratum alpha := by
    intro z
    rw [← Set.mem_iUnion, ← data.zeroFibre_eq_iUnion]
    exact z.property
  choose alpha halpha using hstratum
  have hpivotExists : ∀ z : data.zeroFibre, ∃ I : Finset (Fin m),
      (z : NSRSAmbient d) ∈ normalPivotCell data.forward I := by
    intro z
    have hz : (z : NSRSAmbient d) ∈
        ⋃ I : Finset (Fin m), normalPivotCell data.forward I := by
      rw [iUnion_normalPivotCell_eq_univ]
      exact mem_univ _
    exact Set.mem_iUnion.mp hz
  choose pivot hpivot using hpivotExists
  choose rA hrA _ _ harea using fun z =>
    exists_actualZeroSlice_all_measurable_subcells_area_certificate
      data hclean howner (alpha z) (halpha z)
  choose rW hrW hweighted using fun z : data.zeroFibre =>
    exists_owned_actualZeroSlice_weighted_area data hclean (z : NSRSAmbient d)
      howner (alpha z) (halpha z)
  choose rG hrG hgeom _ using fun z : data.zeroFibre =>
    exists_energySafeStrengthenedInverseRectangleGeometry_weightedLimit
      hclean howner prior (alpha z) (halpha z)
  let energyCap : data.zeroFibre → ℝ := fun z =>
    min 1 (‖(z : NSRSAmbient d)‖ + 1)⁻¹
  have henergyCap : ∀ z, 0 < energyCap z := fun z => by
    exact lt_min zero_lt_one (inv_pos.mpr (by positivity))
  let R : data.zeroFibre → ℝ := fun z =>
    min (rA z) (min (rW z) (min (rG z) (energyCap z)))
  have hR : ∀ z, 0 < R z := fun z => by
    exact lt_min (hrA z) (lt_min (hrW z) (lt_min (hrG z) (henergyCap z)))
  have hRA : ∀ z, R z ≤ rA z := fun z => min_le_left _ _
  have hRW : ∀ z, R z ≤ rW z := fun z =>
    (min_le_right _ _).trans (min_le_left _ _)
  have hRG : ∀ z, R z ≤ rG z := fun z =>
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRE : ∀ z, R z ≤ energyCap z := fun z =>
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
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
          (closedBall_subset_closedBall (hRA (centers i)))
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
          (fun _ ht => closedBall_subset_closedBall (hRA (centers i)) ht.1)
          (hcell i)).2.2.2.2.2 }
  let owner : ℕ → ι := fun i => alpha (centers i)
  have hexact : HasExactOwnedPrincipalCells data hclean stratumDim A owner := by
    refine
      { cell_owned := ?_
        dimension_eq := fun i => hdim _ _ (halpha (centers i))
        weighted_area := ?_ }
    · intro i y hy
      have hyB : y ∈ B i := by simpa only [A, anchored, B] using hy
      rw [← himageEq i] at hyB
      rcases hyB with ⟨t, ht, rfl⟩
      exact (hweighted (centers i) (cell i)
        (fun _ ht => closedBall_subset_closedBall (hRW (centers i)) ht.1)
        (hcell i)).1 t ht
    · intro i w hw
      have heq := (hweighted (centers i) (cell i)
        (fun _ ht => closedBall_subset_closedBall (hRW (centers i)) ht.1)
        (hcell i)).2.2 w hw
      simp only [A, anchored]
      rw [show disjointifyCover U i ∩ data.zeroFibre = B i by rfl, ← himageEq i]
      simpa only [owner, hdim _ _ (halpha (centers i))] using heq
  have henergyStrengthened :
      HasEnergySafeStrengthenedFiniteNoiseCells data hclean A owner := by
    refine
      { centre_owned := fun i => halpha (centers i)
        pivot := fun i => pivot (centers i)
        centre_mem_pivot := fun i => hpivot (centers i)
        energy_safe_geometry := ?_ }
    intro i p hp
    apply hgeom (centers i) p
    exact ⟨closedBall_subset_closedBall (hRG (centers i)) hp.1,
      closedBall_subset_closedBall (hRG (centers i)) hp.2⟩
  let hstrengthened : HasStrengthenedFiniteNoiseCells data hclean A owner :=
    henergyStrengthened.toStrengthened
  have hsafe : HasEnergySafeCertifiedRadii data hclean A := by
    refine ⟨?_, ?_⟩
    · intro i
      exact (hRE (centers i)).trans (min_le_left _ _)
    · intro i
      have hle : R (centers i) ≤
          (‖(centers i : NSRSAmbient d)‖ + 1)⁻¹ :=
        (hRE (centers i)).trans (min_le_right _ _)
      have hpos : 0 < ‖(centers i : NSRSAmbient d)‖ + 1 := by positivity
      change R (centers i) * (‖(centers i : NSRSAmbient d)‖ + 1) ≤ 1
      calc
        R (centers i) * (‖(centers i : NSRSAmbient d)‖ + 1) ≤
            (‖(centers i : NSRSAmbient d)‖ + 1)⁻¹ *
              (‖(centers i : NSRSAmbient d)‖ + 1) := by gcongr
        _ = 1 := inv_mul_cancel₀ hpos.ne'
  exact ⟨A, owner, henergyStrengthened, hstrengthened, hexact, hsafe⟩

end
end VPSP.N1JointEnergySafeCertifiedAllocation20260925

#print axioms VPSP.N1JointEnergySafeCertifiedAllocation20260925.exists_jointEnergySafeCertifiedAllocation
#print axioms VPSP.N1JointEnergySafeCertifiedAllocation20260925.HasEnergySafeStrengthenedFiniteNoiseCells.toStrengthened
