import Research.NoiseSelectedRectification.N1MovingCentreQuantitativeReplacementChart20260925
import Research.NoiseSelectedRectification.N1FixedPivotFixedGridBorelClosure20260925

/-!
# Borel reciprocal-grid selector for the quantitative replacement chart

The quantitative replacement certificate removes the independently chosen
IFT source from the local COV contract.  On a fixed stratum/pivot piece, the
determinant and frozen-projection layers are already Borel.  This file treats
the new clause introduced by that replacement: injectivity of the moving
explicit chart on a moving ball.

For an arbitrary jointly continuous moving map, failure of injectivity is an
`F_sigma` projection after compact exhaustion of the two collision witnesses,
with a reciprocal lower bound on their separation.  Consequently the exact
injectivity layer is Borel.  The full replacement-certificate layers and its
least valid reciprocal-grid index are then Borel/measurable from one precise
producer: joint continuity of the literal replacement chart on the fixed
stratum/pivot piece.  No selected-source graph occurs.
-/

namespace VPSP.N1FixedPivotReplacementSelectorBorel20260925

open MeasureTheory Set Topology Metric
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSFixedGridCOVValidityLayers20260925
open VPSP.P2NSRSMovingCentreDeterminantLayers20260925
open VPSP.P2NSRSMovingCentreSourceSliceLayers20260925
open VPSP.N1MovingCentreQuantitativeReplacementChart20260925
open VPSP.N1FixedPivotCanonicalDeterminantContinuity20260925
open VPSP.N1FixedPivotFixedGridBorelClosure20260925

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- Failure of injectivity on a moving open ball is Borel for a jointly
continuous moving map into a metric space.  The proof retains two actual
collision witnesses and exhausts both by compact balls. -/
theorem measurableSet_injOn_movingBall_of_jointContinuous
    {X E F : Type*} [TopologicalSpace X]
    [MetricSpace E] [ProperSpace E] [MetricSpace F]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (origin : E) (center : X → E) (hcenter : Continuous center)
    (G : X × E → F) (hG : Continuous G) (r : ℝ) :
    MeasurableSet {x : X | Set.InjOn (fun z => G (x, z))
      (Metric.ball (center x) r)} := by
  let K : ℕ → Set E := fun l => Metric.closedBall origin (l : ℝ)
  let C : ℕ → ℕ → Set (X × (E × E)) := fun j k =>
    {p | dist p.2.1 (center p.1) ≤ r - 1 / ((k : ℝ) + 1) ∧
      dist p.2.2 (center p.1) ≤ r - 1 / ((k : ℝ) + 1) ∧
      1 / ((j : ℝ) + 1) ≤ dist p.2.1 p.2.2 ∧
      G (p.1, p.2.1) = G (p.1, p.2.2)}
  have hclosed : ∀ j k l, IsClosed (Prod.fst ''
      {p : X × (K l × K l) |
        ((p.1, ((p.2.1 : E), (p.2.2 : E))) : X × (E × E)) ∈ C j k}) := by
    intro j k l
    letI : CompactSpace (K l) :=
      isCompact_iff_compactSpace.mp
        (ProperSpace.isCompact_closedBall origin (l : ℝ))
    have hlift : Continuous (fun p : X × (K l × K l) =>
        ((p.1, ((p.2.1 : E), (p.2.2 : E))) : X × (E × E))) :=
      continuous_fst.prodMk
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
    have hC : IsClosed (C j k) := by
      have hy : Continuous (fun p : X × (E × E) =>
          dist p.2.1 (center p.1)) :=
        (continuous_fst.comp continuous_snd).dist (hcenter.comp continuous_fst)
      have hz : Continuous (fun p : X × (E × E) =>
          dist p.2.2 (center p.1)) :=
        (continuous_snd.comp continuous_snd).dist (hcenter.comp continuous_fst)
      have hyz : Continuous (fun p : X × (E × E) =>
          dist p.2.1 p.2.2) :=
        (continuous_fst.comp continuous_snd).dist
          (continuous_snd.comp continuous_snd)
      have hGy : Continuous (fun p : X × (E × E) => G (p.1, p.2.1)) :=
        hG.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
      have hGz : Continuous (fun p : X × (E × E) => G (p.1, p.2.2)) :=
        hG.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
      unfold C
      let A : Set (X × (E × E)) :=
        {p | dist p.2.1 (center p.1) ≤ r - 1 / ((k : ℝ) + 1)}
      let B : Set (X × (E × E)) :=
        {p | dist p.2.2 (center p.1) ≤ r - 1 / ((k : ℝ) + 1)}
      let D : Set (X × (E × E)) :=
        {p | 1 / ((j : ℝ) + 1) ≤ dist p.2.1 p.2.2}
      let Q : Set (X × (E × E)) :=
        {p | G (p.1, p.2.1) = G (p.1, p.2.2)}
      have hclosed' : IsClosed (A ∩ (B ∩ (D ∩ Q))) :=
        (isClosed_le hy continuous_const).inter
          ((isClosed_le hz continuous_const).inter
            ((isClosed_le continuous_const hyz).inter (isClosed_eq hGy hGz)))
      convert hclosed' using 1
      ext p
      simp only [A, B, D, Q, mem_inter_iff, mem_setOf_eq]
    apply isClosedMap_fst_of_compactSpace
    exact hC.preimage hlift
  have hbadMeas : MeasurableSet (⋃ j : ℕ, ⋃ k : ℕ, ⋃ l : ℕ,
      Prod.fst '' {p : X × (K l × K l) |
        ((p.1, ((p.2.1 : E), (p.2.2 : E))) : X × (E × E)) ∈ C j k}) :=
    MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun k =>
      MeasurableSet.iUnion fun l => (hclosed j k l).measurableSet
  have heq : {x : X | ¬ Set.InjOn (fun z => G (x, z))
      (Metric.ball (center x) r)} =
      ⋃ j : ℕ, ⋃ k : ℕ, ⋃ l : ℕ,
        Prod.fst '' {p : X × (K l × K l) |
          ((p.1, ((p.2.1 : E), (p.2.2 : E))) : X × (E × E)) ∈ C j k} := by
    ext x
    constructor
    · intro hx
      simp only [Set.InjOn] at hx
      push_neg at hx
      rcases hx with ⟨y, hy, z, hz, hGyz, hyz⟩
      change dist y (center x) < r at hy
      change dist z (center x) < r at hz
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (dist_pos.mpr hyz)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt
        (lt_min (sub_pos.mpr hy) (sub_pos.mpr hz))
      obtain ⟨l, hly⟩ := exists_nat_ge (max (dist y origin) (dist z origin))
      apply Set.mem_iUnion.2
      refine ⟨j, Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨l, ?_⟩⟩⟩
      let yK : K l := ⟨y, by
        simpa [K, dist_comm] using (le_trans (le_max_left _ _) hly)⟩
      let zK : K l := ⟨z, by
        simpa [K, dist_comm] using (le_trans (le_max_right _ _) hly)⟩
      refine ⟨(x, (yK, zK)), ?_, rfl⟩
      change dist y (center x) ≤ r - 1 / ((k : ℝ) + 1) ∧
        dist z (center x) ≤ r - 1 / ((k : ℝ) + 1) ∧
        1 / ((j : ℝ) + 1) ≤ dist y z ∧
        G (x, y) = G (x, z)
      exact ⟨by linarith [hk.trans_le (min_le_left _ _)],
        by linarith [hk.trans_le (min_le_right _ _)], hj.le, hGyz⟩
    · intro hx
      rcases Set.mem_iUnion.1 hx with ⟨j, hx⟩
      rcases Set.mem_iUnion.1 hx with ⟨k, hx⟩
      rcases Set.mem_iUnion.1 hx with ⟨l, hx⟩
      rcases hx with ⟨⟨x', yz⟩, hCmem, hxx⟩
      change x' = x at hxx
      subst x'
      rcases hCmem with ⟨hy, hz, hyz, hGyz⟩
      change dist (yz.1 : E) (center x) ≤ r - 1 / ((k : ℝ) + 1) at hy
      change dist (yz.2 : E) (center x) ≤ r - 1 / ((k : ℝ) + 1) at hz
      change 1 / ((j : ℝ) + 1) ≤ dist (yz.1 : E) (yz.2 : E) at hyz
      change G (x, (yz.1 : E)) = G (x, (yz.2 : E)) at hGyz
      simp only [Set.InjOn]
      push_neg
      refine ⟨(yz.1 : E), ?_, (yz.2 : E), ?_, hGyz, ?_⟩
      · rw [Metric.mem_ball]
        have hkpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
        exact by linarith
      · rw [Metric.mem_ball]
        have hkpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
        exact by linarith
      · exact dist_pos.mp (lt_of_lt_of_le (by positivity) hyz)
  have hbad : MeasurableSet {x : X | ¬ Set.InjOn (fun z => G (x, z))
      (Metric.ball (center x) r)} := by rwa [heq]
  have htarget : {x : X | Set.InjOn (fun z => G (x, z))
      (Metric.ball (center x) r)} =
      {x : X | ¬ Set.InjOn (fun z => G (x, z))
        (Metric.ball (center x) r)}ᶜ := by
    ext x
    simp
  rw [htarget]
  exact hbad.compl

/-- The literal replacement chart, with its centre restricted to one existing
stratum/pivot piece. -/
def fixedPivotQuantitativeReplacementChart
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι)
    (I : Finset (Fin m)) :
    StratumPivotPiece data alpha I × NSRSAmbient d → NSRSAmbient d :=
  fun p => quantitativeReplacementChart data hclean p.1.toStratum p.2

/-- The exact remaining producer for the replacement selector on a fixed
pivot piece.  Unlike selected-source naturality, this concerns an explicit
formula rather than a family of `Classical.choose`d partial homeomorphisms. -/
def HasJointContinuousFixedPivotQuantitativeReplacementChart
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι)
    (I : Finset (Fin m)) : Prop :=
  Continuous (fixedPivotQuantitativeReplacementChart data hclean alpha I)

theorem measurableSet_fixedPivotReplacementInjectivityLayer
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι)
    (I : Finset (Fin m))
    (hchart : HasJointContinuousFixedPivotQuantitativeReplacementChart
      data hclean alpha I) (n : ℕ) :
    MeasurableSet {x : StratumPivotPiece data alpha I |
      Set.InjOn (quantitativeReplacementChart data hclean x.toStratum)
        (localCOVCellSource (x : NSRSAmbient d) (1 / ((n : ℝ) + 1)))} := by
  exact measurableSet_injOn_movingBall_of_jointContinuous
    (0 : NSRSAmbient d)
    (fun x : StratumPivotPiece data alpha I => (x : NSRSAmbient d))
    continuous_subtype_val
    (fixedPivotQuantitativeReplacementChart data hclean alpha I)
    hchart (1 / ((n : ℝ) + 1))

/-- Every exact replacement-certificate layer is Borel on a fixed
stratum/pivot piece once the literal explicit chart is jointly continuous.
Projection and determinant regularity are discharged by the existing fixed
pivot theorems; ownership is the existing closed moving-ball layer. -/
theorem measurableSet_fixedPivotFullReplacementCertificateLayer
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι)
    (I : Finset (Fin m))
    (hchart : HasJointContinuousFixedPivotQuantitativeReplacementChart
      data hclean alpha I) (n : ℕ) :
    MeasurableSet {x : StratumPivotPiece data alpha I |
      IsReciprocalGridQuantitativeReplacementOwnedCOVCell
        data hclean alpha x.toStratum n} := by
  let injLayer : Set (StratumPivotPiece data alpha I) :=
    {x | Set.InjOn (quantitativeReplacementChart data hclean x.toStratum)
      (localCOVCellSource (x : NSRSAmbient d) (1 / ((n : ℝ) + 1)))}
  let ownerLayer : Set (StratumPivotPiece data alpha I) :=
    {x | x.toStratum ∈ FixedGridTargetOwnershipLayer data alpha n}
  let compatibilityLayer : Set (StratumPivotPiece data alpha I) :=
    {x | x.toStratum ∈ FixedGridProjectedCompatibilityLayer data alpha n}
  let lowerLayer : Set (StratumPivotPiece data alpha I) :=
    {x | x.toStratum ∈ FixedGridDeterminantLowerLayer data hclean alpha n}
  let oscillationLayer : Set (StratumPivotPiece data alpha I) :=
    {x | x.toStratum ∈ FixedGridDeterminantOscillationLayer data hclean alpha n}
  have hinj : MeasurableSet injLayer :=
    measurableSet_fixedPivotReplacementInjectivityLayer
      data hclean alpha I hchart n
  have howner : MeasurableSet ownerLayer :=
    measurableSet_fixedPivotTargetOwnershipLayer data alpha I n
  have hcompat : MeasurableSet compatibilityLayer :=
    measurableSet_fixedPivotProjectedCompatibilityLayer
      data hclean alpha I n
  have hlower : MeasurableSet lowerLayer :=
    (isClosed_fixedPivotDeterminantLowerLayer
      data hclean alpha I n).measurableSet
  have hosc : MeasurableSet oscillationLayer :=
    measurableSet_fixedPivotDeterminantOscillationLayer
      data hclean alpha I n
  have heq : {x : StratumPivotPiece data alpha I |
      IsReciprocalGridQuantitativeReplacementOwnedCOVCell
        data hclean alpha x.toStratum n} =
      injLayer ∩ ownerLayer ∩ compatibilityLayer ∩ lowerLayer ∩
        oscillationLayer := by
    ext x
    simp only [mem_setOf_eq, mem_inter_iff]
    let r : ℝ := 1 / ((n : ℝ) + 1)
    have hr : 0 < r := by dsimp [r]; positivity
    have hchartEq := quantitativeReplacementChart_eq_localCOVCellChart
      data hclean (x : NSRSAmbient d)
    constructor
    · intro h
      rcases h with ⟨_, _, _, hinj', _, _, hlower', hosc', hslice, howner'⟩
      have hcompat' : x.toStratum ∈
          FixedGridProjectedCompatibilityLayer data alpha n := by
        apply (fixedBall_projectedCompatibility_iff_no_false_projectedEquality
          data x r).1
        exact (fixedBall_sliceRecognition_iff_projectedCompatibility_of_ownership
          data hclean alpha x.toStratum r howner').1 hslice
      have hinjQ : Set.InjOn
          (quantitativeReplacementChart data hclean x.toStratum)
          (localCOVCellSource (x : NSRSAmbient d) r) := by
        rw [quantitativeReplacementChart_eq_localCOVCellChart]
        exact hinj'
      have hoscLayer : x.toStratum ∈
          FixedGridDeterminantOscillationLayer data hclean alpha n := by
        change ∀ z ∈ localCOVCellSource (x : NSRSAmbient d) r,
          |(localCOVCellDerivative data hclean (x : NSRSAmbient d)
              (canonicalTargetToAmbient data hclean x) z).det -
            (localCOVCellDerivative data hclean (x : NSRSAmbient d)
              (canonicalTargetToAmbient data hclean x) x).det| < 1
        have hid : (ContinuousLinearMap.id ℝ (NSRSAmbient d)).det = 1 :=
          LinearMap.det_id
        rw [fderiv_canonical_localCOVCellChart_base, hid]
        simpa [r, StratumPivotPiece.toStratum] using hosc'
      exact ⟨⟨⟨⟨hinjQ, howner'⟩, hcompat'⟩, hlower'⟩, hoscLayer⟩
    · rintro ⟨⟨⟨⟨hinj', howner'⟩, hcompat'⟩, hlower'⟩, hosc'⟩
      have hslice : ∀ z ∈ localCOVCellSource (x : NSRSAmbient d) r,
          z ∈ data.stratum alpha ↔
            rankSelectedOrthogonalProductChart data.forward
              (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) z ∈
              ({VPSP.P1ProjectedDerivativeRankChart.derivativeRangeProjection
                  (fderiv ℝ data.forward (x : NSRSAmbient d))
                  (data.forward (x : NSRSAmbient d))} ×ˢ Set.univ) := by
        apply (fixedBall_sliceRecognition_iff_projectedCompatibility_of_ownership
          data hclean alpha x.toStratum r howner').2
        exact (fixedBall_projectedCompatibility_iff_no_false_projectedEquality
          data x r).2 hcompat'
      unfold IsReciprocalGridQuantitativeReplacementOwnedCOVCell
      unfold IsQuantitativeReplacementOwnedCOVCell
      have hinjLocal : Set.InjOn
          (localCOVCellChart data hclean (x : NSRSAmbient d)
            (canonicalTargetToAmbient data hclean x))
          (localCOVCellSource (x : NSRSAmbient d) r) := by
        rw [← quantitativeReplacementChart_eq_localCOVCellChart]
        exact hinj'
      have hoscLocal : ∀ z ∈ localCOVCellSource (x : NSRSAmbient d) r,
          |(localCOVCellDerivative data hclean (x : NSRSAmbient d)
              (canonicalTargetToAmbient data hclean x) z).det - 1| < 1 := by
        change x.toStratum ∈
          FixedGridDeterminantOscillationLayer data hclean alpha n at hosc'
        change ∀ z ∈ localCOVCellSource (x : NSRSAmbient d)
            (1 / ((n : ℝ) + 1)),
          |(localCOVCellDerivative data hclean (x : NSRSAmbient d)
              (canonicalTargetToAmbient data hclean x) z).det -
            (localCOVCellDerivative data hclean (x : NSRSAmbient d)
              (canonicalTargetToAmbient data hclean x) x).det| < 1 at hosc'
        have hid : (ContinuousLinearMap.id ℝ (NSRSAmbient d)).det = 1 :=
          LinearMap.det_id
        rw [fderiv_canonical_localCOVCellChart_base, hid] at hosc'
        simpa [r] using hosc'
      refine ⟨hr, hr, localCOVCellSource_measurable _ _, hinjLocal,
        localCOVCellChart_measurable _ _ _ _, ?_, hlower', hoscLocal, hslice, howner'⟩
      · intro z hz
        exact localCOVCell_hasFDerivWithinAt data hclean
          (x : NSRSAmbient d) z (canonicalTargetToAmbient data hclean x) _
  rw [heq]
  exact (((hinj.inter howner).inter hcompat).inter hlower).inter hosc

/-- Least reciprocal-grid index for the replacement certificate. -/
noncomputable def fixedPivotReplacementCertificateIndex
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (I : Finset (Fin m))
    (x : StratumPivotPiece data alpha I) : ℕ := by
  classical
  exact Nat.find (exists_reciprocalGridQuantitativeReplacementOwnedCOVCell
    data hclean howner alpha x.toStratum)

theorem measurable_fixedPivotReplacementCertificateIndex
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (I : Finset (Fin m))
    (hchart : HasJointContinuousFixedPivotQuantitativeReplacementChart
      data hclean alpha I) :
    Measurable (fixedPivotReplacementCertificateIndex
      data hclean howner alpha I) := by
  classical
  let p : StratumPivotPiece data alpha I → ℕ → Prop := fun x n =>
    IsReciprocalGridQuantitativeReplacementOwnedCOVCell
      data hclean alpha x.toStratum n
  have hex : ∀ x, ∃ n, p x n := fun x =>
    exists_reciprocalGridQuantitativeReplacementOwnedCOVCell
      data hclean howner alpha x.toStratum
  have hp : ∀ n, MeasurableSet {x | p x n} := fun n =>
    measurableSet_fixedPivotFullReplacementCertificateLayer
      data hclean alpha I hchart n
  unfold fixedPivotReplacementCertificateIndex
  change Measurable (fun x => Nat.find (hex x))
  exact measurable_find (p := p) hex hp

end
end VPSP.N1FixedPivotReplacementSelectorBorel20260925

#print axioms VPSP.N1FixedPivotReplacementSelectorBorel20260925.measurableSet_injOn_movingBall_of_jointContinuous
#print axioms VPSP.N1FixedPivotReplacementSelectorBorel20260925.measurableSet_fixedPivotFullReplacementCertificateLayer
#print axioms VPSP.N1FixedPivotReplacementSelectorBorel20260925.measurable_fixedPivotReplacementCertificateIndex
