import Research.NoiseSelectedRectification.P2NSRSMovingCentreDeterminantLayers20260925

/-!
# Moving-centre source and slice validity layers

The slice clause is first stripped of the pointwise IFT chart: membership in
its zero slice is exactly equality of two frozen derivative-range projection
values.  On the already closed target-ownership layer, slice recognition is
therefore equivalent to projected-fibre compatibility.  Its only possible
failure is a projected equality with unequal original residual values.

The file also gives proper-space compact-exhaustion middleware for moving
source graphs.  The remaining primitives are stated at their exact joint
types; current pointwise IFT APIs do not provide them as the centre varies.
-/

namespace VPSP.P2NSRSMovingCentreSourceSliceLayers20260925

open MeasureTheory Set Topology
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSFixedGridCOVValidityLayers20260925
open VPSP.P2NSRSMovingCentreDeterminantLayers20260925

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- Ambient-valued frozen range projection, avoiding a varying subtype in
the output type. -/
def frozenRangeProjectionValue
    (data : NSRSFibreSkeleton d m ι) (x z : NSRSAmbient d) : NSRSAmbient m :=
  (derivativeRangeProjection (fderiv ℝ data.forward x) (data.forward z) :
    (fderiv ℝ data.forward x).toLinearMap.range)

/-- The chart zero-slice test is exactly equality of ambientized frozen range
projection values.  No moving-chart regularity is used. -/
theorem mem_rankSelected_zeroSlice_iff_frozenRangeProjectionValue_eq
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x z : NSRSAmbient d) :
    rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x z ∈
        ({derivativeRangeProjection (fderiv ℝ data.forward x)
          (data.forward x)} ×ˢ Set.univ) ↔
      frozenRangeProjectionValue data x z =
        frozenRangeProjectionValue data x x := by
  simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
  rw [rankSelectedOrthogonalProductChart_fst]
  exact Subtype.ext_iff

/-- Equality of original residual values always implies equality after the
frozen range projection. -/
theorem frozenRangeProjectionValue_eq_of_forward_eq
    (data : NSRSFibreSkeleton d m ι) {x z : NSRSAmbient d}
    (h : data.forward z = data.forward x) :
    frozenRangeProjectionValue data x z =
      frozenRangeProjectionValue data x x := by
  unfold frozenRangeProjectionValue
  rw [h]

/-- On a ball already satisfying literal target ownership, slice recognition
is exactly original/projected fibre compatibility. -/
theorem fixedBall_sliceRecognition_iff_projectedCompatibility_of_ownership
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (alpha : ι) (x : data.stratum alpha) (r : ℝ)
    (hownership : ∀ z ∈ Metric.ball (x : NSRSAmbient d) r,
      data.forward z = data.target ↔ z ∈ data.stratum alpha) :
    (∀ z ∈ Metric.ball (x : NSRSAmbient d) r,
      z ∈ data.stratum alpha ↔
        rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) z ∈
          ({derivativeRangeProjection
              (fderiv ℝ data.forward (x : NSRSAmbient d))
              (data.forward (x : NSRSAmbient d))} ×ˢ Set.univ)) ↔
    (∀ z ∈ Metric.ball (x : NSRSAmbient d) r,
      data.forward z = data.forward x ↔
        frozenRangeProjectionValue data x z =
          frozenRangeProjectionValue data x x) := by
  have hx : data.forward (x : NSRSAmbient d) = data.target :=
    forward_eq_target_of_mem_stratum data alpha x.property
  constructor
  · intro hslice z hz
    rw [hx, hownership z hz, hslice z hz]
    exact mem_rankSelected_zeroSlice_iff_frozenRangeProjectionValue_eq
      data hclean x z
  · intro hcompat z hz
    rw [← hownership z hz, ← hx, hcompat z hz]
    exact (mem_rankSelected_zeroSlice_iff_frozenRangeProjectionValue_eq
      data hclean x z).symm

/-- Because the forward implication is automatic, projected compatibility is
equivalent to excluding the sole failure mode: equal frozen projections but
unequal original residual values. -/
theorem fixedBall_projectedCompatibility_iff_no_false_projectedEquality
    (data : NSRSFibreSkeleton d m ι) (x : NSRSAmbient d) (r : ℝ) :
    (∀ z ∈ Metric.ball x r,
      data.forward z = data.forward x ↔
        frozenRangeProjectionValue data x z =
          frozenRangeProjectionValue data x x) ↔
    (∀ z ∈ Metric.ball x r,
      frozenRangeProjectionValue data x z =
          frozenRangeProjectionValue data x x →
        data.forward z = data.forward x) := by
  constructor
  · intro h z hz
    exact (h z hz).mpr
  · intro h z hz
    exact ⟨frozenRangeProjectionValue_eq_of_forward_eq data,
      h z hz⟩

/-- Projection of a closed witness relation intersected with a moving open
ball is Borel when the witness metric space is proper. -/
theorem measurableSet_exists_mem_ball_and_mem_closed_of_proper
    {X E : Type*} [TopologicalSpace X] [PseudoMetricSpace E] [ProperSpace E]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (origin : E) (center : X → E) (hcenter : Continuous center)
    (C : Set (X × E)) (hC : IsClosed C) (r : ℝ) :
    MeasurableSet {x : X | ∃ z : E, dist z (center x) < r ∧ (x, z) ∈ C} := by
  let K : ℕ → Set E := fun l => Metric.closedBall origin (l : ℝ)
  have hclosed : ∀ k l, IsClosed (Prod.fst ''
      {p : X × K l |
        dist (p.2 : E) (center p.1) ≤ r - 1 / ((k : ℝ) + 1) ∧
        (p.1, (p.2 : E)) ∈ C}) := by
    intro k l
    letI : CompactSpace (K l) :=
      isCompact_iff_compactSpace.mp (ProperSpace.isCompact_closedBall origin (l : ℝ))
    have hlift : Continuous (fun p : X × K l => (p.1, (p.2 : E))) :=
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    have hdist : Continuous (fun p : X × K l =>
        dist (p.2 : E) (center p.1)) :=
      (continuous_subtype_val.comp continuous_snd).dist
        (hcenter.comp continuous_fst)
    apply isClosedMap_fst_of_compactSpace
    exact (isClosed_le hdist continuous_const).inter (hC.preimage hlift)
  have hmeas : MeasurableSet (⋃ k : ℕ, ⋃ l : ℕ, Prod.fst ''
      {p : X × K l |
        dist (p.2 : E) (center p.1) ≤ r - 1 / ((k : ℝ) + 1) ∧
        (p.1, (p.2 : E)) ∈ C}) :=
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun l =>
      (hclosed k l).measurableSet
  suffices heq : {x : X | ∃ z : E, dist z (center x) < r ∧ (x, z) ∈ C} =
      ⋃ k : ℕ, ⋃ l : ℕ, Prod.fst ''
        {p : X × K l |
          dist (p.2 : E) (center p.1) ≤ r - 1 / ((k : ℝ) + 1) ∧
          (p.1, (p.2 : E)) ∈ C} by rwa [heq]
  ext x
  constructor
  · rintro ⟨z, hzball, hzC⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hzball)
    obtain ⟨l, hl⟩ := exists_nat_ge (dist z origin)
    apply Set.mem_iUnion.2
    refine ⟨k, Set.mem_iUnion.2 ⟨l, ?_⟩⟩
    let zK : K l := ⟨z, by simpa [K, dist_comm] using hl⟩
    exact ⟨(x, zK), ⟨by dsimp [zK]; linarith, hzC⟩, rfl⟩
  · intro hx
    rcases Set.mem_iUnion.1 hx with ⟨k, hx⟩
    rcases Set.mem_iUnion.1 hx with ⟨l, hx⟩
    rcases hx with ⟨⟨y, z⟩, ⟨hzball, hzC⟩, hy⟩
    change y = x at hy
    subst y
    refine ⟨(z : E), ?_, hzC⟩
    have hpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
    linarith

/-- Joint graph of the pointwise IFT chart sources. -/
def rankSelectedChartSourceGraph
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι) :
    Set (data.stratum alpha × NSRSAmbient d) :=
  {p | p.2 ∈ (rankSelectedOrthogonalProductChart data.forward
    (hclean.1.of_le (by norm_num)) (p.1 : NSRSAmbient d)).source}

/-- Exact moving-source primitive absent from the current pointwise IFT API. -/
def HasOpenRankSelectedChartSourceGraph
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι) : Prop :=
  IsOpen (rankSelectedChartSourceGraph data hclean alpha)

/-- Under the exact joint source-graph primitive, every fixed-grid source
inclusion layer is Borel. -/
theorem measurableSet_fixedGridSourceInclusionLayer_of_openGraph
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι)
    (hgraph : HasOpenRankSelectedChartSourceGraph data hclean alpha)
    (n : ℕ) :
    MeasurableSet {x : data.stratum alpha |
      localCOVCellSource (x : NSRSAmbient d) (1 / ((n : ℝ) + 1)) ⊆
        (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)).source} := by
  let r : ℝ := 1 / ((n : ℝ) + 1)
  have hfailure := measurableSet_exists_mem_ball_and_mem_closed_of_proper
    (X := data.stratum alpha) (E := NSRSAmbient d)
    (0 : NSRSAmbient d) (fun x : data.stratum alpha => (x : NSRSAmbient d))
    continuous_subtype_val (rankSelectedChartSourceGraph data hclean alpha)ᶜ
    hgraph.isClosed_compl r
  have heq : {x : data.stratum alpha |
      localCOVCellSource (x : NSRSAmbient d) r ⊆
        (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)).source} =
      {x : data.stratum alpha | ∃ z : NSRSAmbient d,
        dist z (x : NSRSAmbient d) < r ∧
        (x, z) ∈ (rankSelectedChartSourceGraph data hclean alpha)ᶜ}ᶜ := by
    ext x
    constructor
    · intro hx hfail
      rcases hfail with ⟨z, hzball, hzbad⟩
      exact hzbad (hx hzball)
    · intro hx z hz
      by_contra hzsource
      exact hx ⟨z, hz, hzsource⟩
  rw [heq]
  exact hfailure.compl

/-- A projected-equality/original-inequality failure projection is Borel in
a proper witness space when both joint fields are continuous.  Original
inequality is exhausted by the closed thresholds `1/(j+1) ≤ dist`. -/
theorem measurableSet_exists_mem_ball_projected_eq_value_ne_of_jointContinuous
    {X E F G : Type*} [TopologicalSpace X]
    [PseudoMetricSpace E] [ProperSpace E]
    [MetricSpace F] [MetricSpace G]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (origin : E) (center : X → E) (hcenter : Continuous center)
    (P : X × E → F) (hP : Continuous P)
    (V : E → G) (hV : Continuous V) (r : ℝ) :
    MeasurableSet {x : X | ∃ z : E, dist z (center x) < r ∧
      P (x, z) = P (x, center x) ∧ V z ≠ V (center x)} := by
  let base : X × E → X × E := fun p => (p.1, center p.1)
  have hbase : Continuous base :=
    continuous_fst.prodMk (hcenter.comp continuous_fst)
  let C : ℕ → Set (X × E) := fun j =>
    {p | P p = P (base p) ∧
      1 / ((j : ℝ) + 1) ≤ dist (V p.2) (V (center p.1))}
  have hC : ∀ j, IsClosed (C j) := by
    intro j
    have hdist : Continuous (fun p : X × E =>
        dist (V p.2) (V (center p.1))) :=
      (hV.comp continuous_snd).dist
        (hV.comp (hcenter.comp continuous_fst))
    exact (isClosed_eq hP (hP.comp hbase)).inter
      (isClosed_le continuous_const hdist)
  have hmeas : MeasurableSet (⋃ j : ℕ,
      {x : X | ∃ z : E, dist z (center x) < r ∧ (x, z) ∈ C j}) :=
    MeasurableSet.iUnion fun j =>
      measurableSet_exists_mem_ball_and_mem_closed_of_proper
        origin center hcenter (C j) (hC j) r
  suffices heq : {x : X | ∃ z : E, dist z (center x) < r ∧
      P (x, z) = P (x, center x) ∧ V z ≠ V (center x)} =
      ⋃ j : ℕ, {x : X | ∃ z : E,
        dist z (center x) < r ∧ (x, z) ∈ C j} by rwa [heq]
  ext x
  constructor
  · rintro ⟨z, hzball, hzP, hzV⟩
    have hdist : 0 < dist (V z) (V (center x)) := dist_pos.mpr hzV
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hdist
    exact Set.mem_iUnion.2 ⟨j, ⟨z, hzball, hzP, hj.le⟩⟩
  · intro hx
    rcases Set.mem_iUnion.1 hx with ⟨j, z, hzball, hzP, hzdist⟩
    refine ⟨z, hzball, hzP, ?_⟩
    intro heq
    rw [heq, dist_self] at hzdist
    have hpos : 0 < 1 / ((j : ℝ) + 1) := by positivity
    linarith

/-- Exact joint primitive for the ambient-valued frozen range projection. -/
def HasJointContinuousFrozenRangeProjection
    (data : NSRSFibreSkeleton d m ι) (alpha : ι) : Prop :=
  Continuous (fun p : data.stratum alpha × NSRSAmbient d =>
    frozenRangeProjectionValue data p.1 p.2)

/-- Fixed-grid projected-fibre compatibility layer. -/
def FixedGridProjectedCompatibilityLayer
    (data : NSRSFibreSkeleton d m ι) (alpha : ι) (n : ℕ) :
    Set (data.stratum alpha) :=
  let r : ℝ := 1 / ((n : ℝ) + 1)
  {x | ∀ z ∈ Metric.ball (x : NSRSAmbient d) r,
    frozenRangeProjectionValue data x z =
        frozenRangeProjectionValue data x x →
      data.forward z = data.forward x}

/-- Joint continuity of the frozen projection closes the projected-fibre
compatibility layer by the preceding compact exhaustion. -/
theorem measurableSet_fixedGridProjectedCompatibilityLayer_of_jointContinuous
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι)
    (hprojection : HasJointContinuousFrozenRangeProjection data alpha)
    (n : ℕ) :
    MeasurableSet (FixedGridProjectedCompatibilityLayer data alpha n) := by
  let r : ℝ := 1 / ((n : ℝ) + 1)
  have hfailure :=
    measurableSet_exists_mem_ball_projected_eq_value_ne_of_jointContinuous
      (X := data.stratum alpha) (E := NSRSAmbient d)
      (F := NSRSAmbient m) (G := NSRSAmbient m)
      (0 : NSRSAmbient d) (fun x : data.stratum alpha => (x : NSRSAmbient d))
      continuous_subtype_val
      (fun p : data.stratum alpha × NSRSAmbient d =>
        frozenRangeProjectionValue data p.1 p.2) hprojection
      data.forward hclean.1.continuous r
  have heq : FixedGridProjectedCompatibilityLayer data alpha n =
      {x : data.stratum alpha | ∃ z : NSRSAmbient d,
        dist z (x : NSRSAmbient d) < r ∧
        frozenRangeProjectionValue data x z =
          frozenRangeProjectionValue data x x ∧
        data.forward z ≠ data.forward x}ᶜ := by
    ext x
    constructor
    · intro h hfail
      rcases hfail with ⟨z, hzball, hzP, hzF⟩
      exact hzF (h z hzball hzP)
    · intro h z hzball hzP
      by_contra hzF
      exact h ⟨z, hzball, hzP, hzF⟩
  rw [heq]
  exact hfailure.compl

/-- On the closed ownership layer, the literal slice-recognition layer can be
replaced exactly by the projected-compatibility layer. -/
theorem ownership_inter_sliceRecognition_eq_ownership_inter_projectedCompatibility
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι) (n : ℕ) :
    FixedGridTargetOwnershipLayer data alpha n ∩
      {x : data.stratum alpha |
        ∀ z ∈ localCOVCellSource (x : NSRSAmbient d) (1 / ((n : ℝ) + 1)),
          z ∈ data.stratum alpha ↔
            rankSelectedOrthogonalProductChart data.forward
              (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) z ∈
              ({derivativeRangeProjection
                  (fderiv ℝ data.forward (x : NSRSAmbient d))
                  (data.forward (x : NSRSAmbient d))} ×ˢ Set.univ)} =
      FixedGridTargetOwnershipLayer data alpha n ∩
        FixedGridProjectedCompatibilityLayer data alpha n := by
  ext x
  constructor
  · rintro ⟨howner, hslice⟩
    refine ⟨howner, ?_⟩
    apply (fixedBall_projectedCompatibility_iff_no_false_projectedEquality
      data x (1 / ((n : ℝ) + 1))).1
    exact (fixedBall_sliceRecognition_iff_projectedCompatibility_of_ownership
      data hclean alpha x (1 / ((n : ℝ) + 1)) howner).1 hslice
  · rintro ⟨howner, hcompat⟩
    refine ⟨howner, ?_⟩
    apply (fixedBall_sliceRecognition_iff_projectedCompatibility_of_ownership
      data hclean alpha x (1 / ((n : ℝ) + 1)) howner).2
    exact (fixedBall_projectedCompatibility_iff_no_false_projectedEquality
      data x (1 / ((n : ℝ) + 1))).2 hcompat

/-- With the two exact joint primitives, the source/slice core becomes Borel
after intersecting the closed ownership layer already present in the full
certificate. -/
theorem measurableSet_ownership_inter_fixedGridSourceSliceCore
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι)
    (hsourceGraph : HasOpenRankSelectedChartSourceGraph data hclean alpha)
    (hprojection : HasJointContinuousFrozenRangeProjection data alpha)
    (n : ℕ) :
    MeasurableSet (FixedGridTargetOwnershipLayer data alpha n ∩
      {x : data.stratum alpha |
        IsFixedGridSourceSliceCore data hclean alpha x n}) := by
  let sourceLayer : Set (data.stratum alpha) :=
    {x | localCOVCellSource (x : NSRSAmbient d) (1 / ((n : ℝ) + 1)) ⊆
      (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)).source}
  have hsource : MeasurableSet sourceLayer :=
    measurableSet_fixedGridSourceInclusionLayer_of_openGraph
      data hclean alpha hsourceGraph n
  have howner : MeasurableSet (FixedGridTargetOwnershipLayer data alpha n) :=
    (isClosed_fixedGridTargetOwnershipLayer data alpha n).measurableSet
  have hcompat : MeasurableSet
      (FixedGridProjectedCompatibilityLayer data alpha n) :=
    measurableSet_fixedGridProjectedCompatibilityLayer_of_jointContinuous
      data hclean alpha hprojection n
  have heq : FixedGridTargetOwnershipLayer data alpha n ∩
      {x : data.stratum alpha |
        IsFixedGridSourceSliceCore data hclean alpha x n} =
      sourceLayer ∩ (FixedGridTargetOwnershipLayer data alpha n ∩
        FixedGridProjectedCompatibilityLayer data alpha n) := by
    ext x
    constructor
    · rintro ⟨hown, hsource', hslice⟩
      refine ⟨hsource', hown, ?_⟩
      apply (fixedBall_projectedCompatibility_iff_no_false_projectedEquality
        data x (1 / ((n : ℝ) + 1))).1
      exact (fixedBall_sliceRecognition_iff_projectedCompatibility_of_ownership
        data hclean alpha x (1 / ((n : ℝ) + 1)) hown).1 hslice
    · rintro ⟨hsource', hown, hcompat'⟩
      refine ⟨hown, hsource', ?_⟩
      apply (fixedBall_sliceRecognition_iff_projectedCompatibility_of_ownership
        data hclean alpha x (1 / ((n : ℝ) + 1)) hown).2
      exact (fixedBall_projectedCompatibility_iff_no_false_projectedEquality
        data x (1 / ((n : ℝ) + 1))).2 hcompat'
  rw [heq]
  exact hsource.inter (howner.inter hcompat)

/-- Full fixed-grid Borel certificate layers follow from exactly three joint
moving-centre primitives: open chart-source graph, continuous frozen range
projection, and continuous canonical determinant. -/
theorem hasBorelReciprocalGridCanonicalOwnedCOVCellLayers_of_jointPrimitives
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι)
    (hsourceGraph : HasOpenRankSelectedChartSourceGraph data hclean alpha)
    (hprojection : HasJointContinuousFrozenRangeProjection data alpha)
    (hdeterminant : HasJointContinuousCanonicalLocalCOVDeterminant
      data hclean alpha) :
    VPSP.P2NSRSFullCOVCertificateLayerBoundary.HasBorelReciprocalGridCanonicalOwnedCOVCellLayers
      data hclean alpha := by
  intro n
  have hsourceSlice : MeasurableSet
      (FixedGridTargetOwnershipLayer data alpha n ∩
        {x : data.stratum alpha |
          IsFixedGridSourceSliceCore data hclean alpha x n}) :=
    measurableSet_ownership_inter_fixedGridSourceSliceCore
      data hclean alpha hsourceGraph hprojection n
  have hlower : MeasurableSet
      (FixedGridDeterminantLowerLayer data hclean alpha n) :=
    (isClosed_fixedGridDeterminantLowerLayer_of_jointContinuous
      data hclean alpha hdeterminant n).measurableSet
  have hosc : MeasurableSet
      (FixedGridDeterminantOscillationLayer data hclean alpha n) :=
    measurableSet_fixedGridDeterminantOscillationLayer_of_jointContinuous
      data hclean alpha hdeterminant n
  have heq : {x : data.stratum alpha |
      IsReciprocalGridCanonicalOwnedCOVCell data hclean alpha x n} =
      (FixedGridTargetOwnershipLayer data alpha n ∩
        {x : data.stratum alpha |
          IsFixedGridSourceSliceCore data hclean alpha x n}) ∩
        (FixedGridDeterminantLowerLayer data hclean alpha n ∩
          FixedGridDeterminantOscillationLayer data hclean alpha n) := by
    ext x
    simp only [mem_setOf_eq, mem_inter_iff]
    rw [isReciprocalGridCanonicalOwnedCOVCell_iff_analyticCore_and_ownership]
    rw [isFixedGridAnalyticCOVCore_iff_sourceSlice_lower_oscillation]
    aesop
  rw [heq]
  exact hsourceSlice.inter (hlower.inter hosc)

end
end VPSP.P2NSRSMovingCentreSourceSliceLayers20260925

#print axioms VPSP.P2NSRSMovingCentreSourceSliceLayers20260925.mem_rankSelected_zeroSlice_iff_frozenRangeProjectionValue_eq
#print axioms VPSP.P2NSRSMovingCentreSourceSliceLayers20260925.fixedBall_sliceRecognition_iff_projectedCompatibility_of_ownership
#print axioms VPSP.P2NSRSMovingCentreSourceSliceLayers20260925.fixedBall_projectedCompatibility_iff_no_false_projectedEquality
#print axioms VPSP.P2NSRSMovingCentreSourceSliceLayers20260925.measurableSet_exists_mem_ball_and_mem_closed_of_proper
#print axioms VPSP.P2NSRSMovingCentreSourceSliceLayers20260925.measurableSet_fixedGridSourceInclusionLayer_of_openGraph
#print axioms VPSP.P2NSRSMovingCentreSourceSliceLayers20260925.measurableSet_exists_mem_ball_projected_eq_value_ne_of_jointContinuous
#print axioms VPSP.P2NSRSMovingCentreSourceSliceLayers20260925.measurableSet_fixedGridProjectedCompatibilityLayer_of_jointContinuous
#print axioms VPSP.P2NSRSMovingCentreSourceSliceLayers20260925.ownership_inter_sliceRecognition_eq_ownership_inter_projectedCompatibility
#print axioms VPSP.P2NSRSMovingCentreSourceSliceLayers20260925.measurableSet_ownership_inter_fixedGridSourceSliceCore
#print axioms VPSP.P2NSRSMovingCentreSourceSliceLayers20260925.hasBorelReciprocalGridCanonicalOwnedCOVCellLayers_of_jointPrimitives
