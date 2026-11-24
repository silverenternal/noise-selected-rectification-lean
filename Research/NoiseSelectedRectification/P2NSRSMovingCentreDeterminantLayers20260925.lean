import Research.NoiseSelectedRectification.P2NSRSFixedGridCOVValidityLayers20260925
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Moving-centre determinant validity layers

This file isolates the ordinary ambient-valued joint determinant primitive
behind the two determinant clauses of a fixed reciprocal-grid COV
certificate.  Joint continuity closes the universal lower-bound layer: its
failure is the projection of an open subset of a product, hence open.

For the strict oscillation layer, joint continuity makes the witness relation
Borel, but its existential projection is the remaining descriptive-set step.
The exact complement/projection equivalence is recorded without assuming
that arbitrary Borel projections are Borel.
-/

namespace VPSP.P2NSRSMovingCentreDeterminantLayers20260925

open MeasureTheory Set Topology
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSFixedGridCOVValidityLayers20260925

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- A general moving-ball lower-bound layer is closed when its scalar field
is jointly continuous. -/
theorem isClosed_forall_mem_ball_abs_ge_of_jointContinuous
    {X E : Type*} [TopologicalSpace X] [PseudoMetricSpace E]
    (center : X → E) (hcenter : Continuous center)
    (J : X × E → ℝ) (hJ : Continuous J) (r a : ℝ) :
    IsClosed {x : X | ∀ z ∈ Metric.ball (center x) r, a ≤ |J (x, z)|} := by
  let bad : Set (X × E) :=
    {p | dist p.2 (center p.1) < r ∧ |J p| < a}
  have hbad : IsOpen bad := by
    exact (isOpen_lt
      (continuous_snd.dist (hcenter.comp continuous_fst)) continuous_const).inter
      (isOpen_lt hJ.abs continuous_const)
  have hproj : IsOpen (Prod.fst '' bad) := isOpenMap_fst bad hbad
  have heq : {x : X | ∀ z ∈ Metric.ball (center x) r, a ≤ |J (x, z)|} =
      (Prod.fst '' bad)ᶜ := by
    ext x
    constructor
    · intro h hximage
      rcases hximage with ⟨⟨y, z⟩, ⟨hzdist, hzJ⟩, hy⟩
      change y = x at hy
      subst y
      exact (not_lt_of_ge (h z hzdist)) hzJ
    · intro h z hzdist
      apply le_of_not_gt
      intro hzJ
      apply h
      exact ⟨(x, z), ⟨hzdist, hzJ⟩, rfl⟩
  rw [heq]
  exact hproj.isClosed_compl

/-- In a proper metric witness space, the projection of a strict moving-ball
condition conjoined with a closed scalar threshold is `Fσ`.  The first natural
index exhausts the open ball by smaller closed balls; the second confines the
witness to a compact ambient ball, so each restricted projection is closed. -/
theorem measurableSet_exists_mem_ball_abs_sub_ge_of_jointContinuous
    {X E : Type*} [TopologicalSpace X] [PseudoMetricSpace E] [ProperSpace E]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (origin : E) (center : X → E) (hcenter : Continuous center)
    (J : X × E → ℝ) (hJ : Continuous J) (r a : ℝ) :
    MeasurableSet {x : X | ∃ z : E, dist z (center x) < r ∧
      a ≤ |J (x, z) - J (x, center x)|} := by
  let K : ℕ → Set E := fun l => Metric.closedBall origin (l : ℝ)
  have hclosed : ∀ k l, IsClosed (Prod.fst ''
      {p : X × K l |
        dist (p.2 : E) (center p.1) ≤ r - 1 / ((k : ℝ) + 1) ∧
        a ≤ |J (p.1, (p.2 : E)) - J (p.1, center p.1)|}) := by
    intro k l
    letI : CompactSpace (K l) :=
      isCompact_iff_compactSpace.mp (ProperSpace.isCompact_closedBall origin (l : ℝ))
    have hlift : Continuous (fun p : X × K l => (p.1, (p.2 : E))) :=
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    have hbase : Continuous (fun p : X × K l => (p.1, center p.1)) :=
      continuous_fst.prodMk (hcenter.comp continuous_fst)
    have hdist : Continuous (fun p : X × K l =>
        dist (p.2 : E) (center p.1)) :=
      (continuous_subtype_val.comp continuous_snd).dist
        (hcenter.comp continuous_fst)
    have hosc : Continuous (fun p : X × K l =>
        |J (p.1, (p.2 : E)) - J (p.1, center p.1)|) :=
      ((hJ.comp hlift).sub (hJ.comp hbase)).abs
    apply isClosedMap_fst_of_compactSpace
    exact (isClosed_le hdist continuous_const).inter
      (isClosed_le continuous_const hosc)
  have hmeas : MeasurableSet (⋃ k : ℕ, ⋃ l : ℕ, Prod.fst ''
      {p : X × K l |
        dist (p.2 : E) (center p.1) ≤ r - 1 / ((k : ℝ) + 1) ∧
        a ≤ |J (p.1, (p.2 : E)) - J (p.1, center p.1)|}) :=
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun l =>
      (hclosed k l).measurableSet
  suffices heq : {x : X | ∃ z : E, dist z (center x) < r ∧
      a ≤ |J (x, z) - J (x, center x)|} =
      ⋃ k : ℕ, ⋃ l : ℕ, Prod.fst ''
        {p : X × K l |
          dist (p.2 : E) (center p.1) ≤ r - 1 / ((k : ℝ) + 1) ∧
          a ≤ |J (p.1, (p.2 : E)) - J (p.1, center p.1)|} by
    rwa [heq]
  ext x
  constructor
  · rintro ⟨z, hzball, hzosc⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hzball)
    obtain ⟨l, hl⟩ := exists_nat_ge (dist z origin)
    apply Set.mem_iUnion.2
    refine ⟨k, Set.mem_iUnion.2 ⟨l, ?_⟩⟩
    let zK : K l := ⟨z, by simpa [K, dist_comm] using hl⟩
    refine ⟨(x, zK), ?_, rfl⟩
    exact ⟨by dsimp [zK]; linarith, hzosc⟩
  · intro hx
    rcases Set.mem_iUnion.1 hx with ⟨k, hx⟩
    rcases Set.mem_iUnion.1 hx with ⟨l, hx⟩
    rcases hx with ⟨⟨y, z⟩, ⟨hzball, hzosc⟩, hy⟩
    change y = x at hy
    subst y
    refine ⟨(z : E), ?_, hzosc⟩
    have hpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
    linarith

/-- The genuine canonical local-COV determinant as an ordinary scalar field
of a stratum centre and an ambient evaluation point. -/
def canonicalLocalCOVDeterminant
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι) :
    data.stratum alpha × NSRSAmbient d → ℝ :=
  fun p => (localCOVCellDerivative data hclean (p.1 : NSRSAmbient d)
    (canonicalTargetToAmbient data hclean (p.1 : NSRSAmbient d)) p.2).det

/-- The exact joint-continuity primitive needed by the determinant validity
layers.  It concerns the existing canonical chart only and adds no atlas or
radius datum. -/
def HasJointContinuousCanonicalLocalCOVDeterminant
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι) : Prop :=
  Continuous (canonicalLocalCOVDeterminant data hclean alpha)

/-- Fixed-grid universal determinant lower-bound centres. -/
def FixedGridDeterminantLowerLayer
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι) (n : ℕ) :
    Set (data.stratum alpha) :=
  let r : ℝ := 1 / ((n : ℝ) + 1)
  {x | ∀ z ∈ Metric.ball (x : NSRSAmbient d) r,
    r ≤ |canonicalLocalCOVDeterminant data hclean alpha (x, z)|}

/-- Joint determinant continuity makes every fixed-grid lower-bound layer
closed, not merely Borel. -/
theorem isClosed_fixedGridDeterminantLowerLayer_of_jointContinuous
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι)
    (hjoint : HasJointContinuousCanonicalLocalCOVDeterminant data hclean alpha)
    (n : ℕ) :
    IsClosed (FixedGridDeterminantLowerLayer data hclean alpha n) := by
  let r : ℝ := 1 / ((n : ℝ) + 1)
  change IsClosed {x : data.stratum alpha |
    ∀ z ∈ Metric.ball (x : NSRSAmbient d) r,
      r ≤ |canonicalLocalCOVDeterminant data hclean alpha (x, z)|}
  exact isClosed_forall_mem_ball_abs_ge_of_jointContinuous
    (fun x : data.stratum alpha => (x : NSRSAmbient d))
    continuous_subtype_val (canonicalLocalCOVDeterminant data hclean alpha)
    hjoint r r

/-- Fixed-grid strict determinant oscillation centres. -/
def FixedGridDeterminantOscillationLayer
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι) (n : ℕ) :
    Set (data.stratum alpha) :=
  let r : ℝ := 1 / ((n : ℝ) + 1)
  {x | ∀ z ∈ Metric.ball (x : NSRSAmbient d) r,
    |canonicalLocalCOVDeterminant data hclean alpha (x, z) -
      canonicalLocalCOVDeterminant data hclean alpha
        (x, (x : NSRSAmbient d))| < 1}

/-- Product witness relation for failure of the strict oscillation layer. -/
def FixedGridDeterminantOscillationFailureRelation
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι) (n : ℕ) :
    Set (data.stratum alpha × NSRSAmbient d) :=
  let r : ℝ := 1 / ((n : ℝ) + 1)
  {p | dist p.2 (p.1 : NSRSAmbient d) < r ∧
    1 ≤ |canonicalLocalCOVDeterminant data hclean alpha p -
      canonicalLocalCOVDeterminant data hclean alpha
        (p.1, (p.1 : NSRSAmbient d))|}

/-- Joint continuity makes the oscillation failure relation Borel. -/
theorem measurableSet_fixedGridDeterminantOscillationFailureRelation_of_jointContinuous
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι)
    (hjoint : HasJointContinuousCanonicalLocalCOVDeterminant data hclean alpha)
    (n : ℕ) :
    MeasurableSet
      (FixedGridDeterminantOscillationFailureRelation data hclean alpha n) := by
  let r : ℝ := 1 / ((n : ℝ) + 1)
  let diag : data.stratum alpha × NSRSAmbient d →
      data.stratum alpha × NSRSAmbient d :=
    fun p => (p.1, (p.1 : NSRSAmbient d))
  have hdiag : Continuous diag :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_fst)
  have hdist : Continuous (fun p : data.stratum alpha × NSRSAmbient d =>
      dist p.2 (p.1 : NSRSAmbient d)) :=
    continuous_snd.dist (continuous_subtype_val.comp continuous_fst)
  have hosc : Continuous (fun p : data.stratum alpha × NSRSAmbient d =>
      |canonicalLocalCOVDeterminant data hclean alpha p -
        canonicalLocalCOVDeterminant data hclean alpha (diag p)|) :=
    (hjoint.sub (hjoint.comp hdiag)).abs
  change MeasurableSet {p : data.stratum alpha × NSRSAmbient d |
    dist p.2 (p.1 : NSRSAmbient d) < r ∧
      1 ≤ |canonicalLocalCOVDeterminant data hclean alpha p -
        canonicalLocalCOVDeterminant data hclean alpha (diag p)|}
  exact (isOpen_lt hdist continuous_const).measurableSet.inter
    (isClosed_le continuous_const hosc).measurableSet

/-- In the finite-dimensional Euclidean ambient, compact exhaustion closes
the strict-oscillation failure projection under the same joint-continuity
primitive. -/
theorem measurableSet_projection_fixedGridDeterminantOscillationFailure_of_jointContinuous
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι)
    (hjoint : HasJointContinuousCanonicalLocalCOVDeterminant data hclean alpha)
    (n : ℕ) :
    MeasurableSet (Prod.fst ''
      FixedGridDeterminantOscillationFailureRelation data hclean alpha n) := by
  let r : ℝ := 1 / ((n : ℝ) + 1)
  have hgeneric :=
    measurableSet_exists_mem_ball_abs_sub_ge_of_jointContinuous
      (X := data.stratum alpha) (E := NSRSAmbient d)
      (0 : NSRSAmbient d) (fun x : data.stratum alpha => (x : NSRSAmbient d))
      continuous_subtype_val (canonicalLocalCOVDeterminant data hclean alpha)
      hjoint r 1
  have heq : Prod.fst ''
      FixedGridDeterminantOscillationFailureRelation data hclean alpha n =
      {x : data.stratum alpha | ∃ z : NSRSAmbient d,
        dist z (x : NSRSAmbient d) < r ∧
        1 ≤ |canonicalLocalCOVDeterminant data hclean alpha (x, z) -
          canonicalLocalCOVDeterminant data hclean alpha
            (x, (x : NSRSAmbient d))|} := by
    ext x
    constructor
    · rintro ⟨⟨y, z⟩, ⟨hzball, hzosc⟩, hy⟩
      change y = x at hy
      subst y
      exact ⟨z, hzball, hzosc⟩
    · rintro ⟨z, hzball, hzosc⟩
      exact ⟨(x, z), ⟨hzball, hzosc⟩, rfl⟩
  rw [heq]
  exact hgeneric

/-- Exact obstruction identity: the strict oscillation layer is the
complement of the first-coordinate projection of its Borel failure relation. -/
theorem fixedGridDeterminantOscillationLayer_eq_compl_projection_failure
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι) (n : ℕ) :
    FixedGridDeterminantOscillationLayer data hclean alpha n =
      (Prod.fst ''
        FixedGridDeterminantOscillationFailureRelation data hclean alpha n)ᶜ := by
  ext x
  constructor
  · intro h hximage
    rcases hximage with ⟨⟨y, z⟩, ⟨hzdist, hbad⟩, hy⟩
    change y = x at hy
    subst y
    exact (not_le_of_gt (h z hzdist)) hbad
  · intro h z hzdist
    apply lt_of_not_ge
    intro hbad
    apply h
    exact ⟨(x, z), ⟨hzdist, hbad⟩, rfl⟩

/-- Therefore the strict oscillation layer is Borel exactly when the
existential failure projection is Borel.  Joint continuity already proves
the relation itself Borel; it does not make arbitrary Borel projections
Borel. -/
theorem measurableSet_fixedGridDeterminantOscillationLayer_iff_projection_failure
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι) (n : ℕ) :
    MeasurableSet (FixedGridDeterminantOscillationLayer data hclean alpha n) ↔
      MeasurableSet (Prod.fst ''
        FixedGridDeterminantOscillationFailureRelation data hclean alpha n) := by
  rw [fixedGridDeterminantOscillationLayer_eq_compl_projection_failure]
  constructor
  · intro h
    simpa only [compl_compl] using h.compl
  · intro h
    exact h.compl

/-- Properness of the finite-dimensional Euclidean ambient discharges the
projection condition, so joint determinant continuity makes every strict
oscillation layer Borel. -/
theorem measurableSet_fixedGridDeterminantOscillationLayer_of_jointContinuous
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι)
    (hjoint : HasJointContinuousCanonicalLocalCOVDeterminant data hclean alpha)
    (n : ℕ) :
    MeasurableSet (FixedGridDeterminantOscillationLayer data hclean alpha n) :=
  (measurableSet_fixedGridDeterminantOscillationLayer_iff_projection_failure
    data hclean alpha n).2
      (measurableSet_projection_fixedGridDeterminantOscillationFailure_of_jointContinuous
        data hclean alpha hjoint n)

/-- The two non-determinant clauses left in the analytic core: moving chart
source inclusion and moving zero-slice recognition. -/
def IsFixedGridSourceSliceCore
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (alpha : ι) (x : data.stratum alpha) (n : ℕ) : Prop :=
  let r : ℝ := 1 / ((n : ℝ) + 1)
  localCOVCellSource (x : NSRSAmbient d) r ⊆
      (VPSP.P1CleanStratumLocalGeometry.rankSelectedOrthogonalProductChart
        data.forward (hclean.1.of_le (by norm_num))
        (x : NSRSAmbient d)).source ∧
    (∀ z ∈ localCOVCellSource (x : NSRSAmbient d) r,
      z ∈ data.stratum alpha ↔
        VPSP.P1CleanStratumLocalGeometry.rankSelectedOrthogonalProductChart
          data.forward (hclean.1.of_le (by norm_num))
          (x : NSRSAmbient d) z ∈
          ({VPSP.P1ProjectedDerivativeRankChart.derivativeRangeProjection
              (fderiv ℝ data.forward (x : NSRSAmbient d))
              (data.forward (x : NSRSAmbient d))} ×ˢ Set.univ))

/-- Exact reassembly of the four-clause analytic core from the source/slice
core and the two named determinant layers. -/
theorem isFixedGridAnalyticCOVCore_iff_sourceSlice_lower_oscillation
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (alpha : ι) (x : data.stratum alpha) (n : ℕ) :
    IsFixedGridAnalyticCOVCore data hclean alpha x n ↔
      IsFixedGridSourceSliceCore data hclean alpha x n ∧
      x ∈ FixedGridDeterminantLowerLayer data hclean alpha n ∧
      x ∈ FixedGridDeterminantOscillationLayer data hclean alpha n := by
  constructor
  · rintro ⟨hsource, hlower, hosc, hslice⟩
    exact ⟨⟨hsource, hslice⟩, hlower, hosc⟩
  · rintro ⟨⟨hsource, hslice⟩, hlower, hosc⟩
    exact ⟨hsource, hlower, hosc, hslice⟩

/-- Borel reassembly after the determinant audit.  Joint determinant
continuity closes the lower layer; the only determinant-side input left is
Borelness of the explicit oscillation failure projection. -/
theorem measurableSet_fixedGridAnalyticCOVCore_of_determinant_primitives
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι) (n : ℕ)
    (hjoint : HasJointContinuousCanonicalLocalCOVDeterminant data hclean alpha)
    (hsourceSlice : MeasurableSet {x : data.stratum alpha |
      IsFixedGridSourceSliceCore data hclean alpha x n})
    (hoscProjection : MeasurableSet (Prod.fst ''
      FixedGridDeterminantOscillationFailureRelation data hclean alpha n)) :
    MeasurableSet {x : data.stratum alpha |
      IsFixedGridAnalyticCOVCore data hclean alpha x n} := by
  have hlower : MeasurableSet
      (FixedGridDeterminantLowerLayer data hclean alpha n) :=
    (isClosed_fixedGridDeterminantLowerLayer_of_jointContinuous
      data hclean alpha hjoint n).measurableSet
  have hosc : MeasurableSet
      (FixedGridDeterminantOscillationLayer data hclean alpha n) :=
    (measurableSet_fixedGridDeterminantOscillationLayer_iff_projection_failure
      data hclean alpha n).2 hoscProjection
  have heq : {x : data.stratum alpha |
      IsFixedGridAnalyticCOVCore data hclean alpha x n} =
      {x : data.stratum alpha |
        IsFixedGridSourceSliceCore data hclean alpha x n} ∩
        (FixedGridDeterminantLowerLayer data hclean alpha n ∩
          FixedGridDeterminantOscillationLayer data hclean alpha n) := by
    ext x
    simp only [mem_setOf_eq, mem_inter_iff]
    exact isFixedGridAnalyticCOVCore_iff_sourceSlice_lower_oscillation
      data hclean alpha x n
  rw [heq]
  exact hsourceSlice.inter (hlower.inter hosc)

/-- After compact exhaustion, joint determinant continuity closes both
determinant clauses.  Only the source/slice core remains as a Borel premise. -/
theorem measurableSet_fixedGridAnalyticCOVCore_of_jointContinuous
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι) (n : ℕ)
    (hjoint : HasJointContinuousCanonicalLocalCOVDeterminant data hclean alpha)
    (hsourceSlice : MeasurableSet {x : data.stratum alpha |
      IsFixedGridSourceSliceCore data hclean alpha x n}) :
    MeasurableSet {x : data.stratum alpha |
      IsFixedGridAnalyticCOVCore data hclean alpha x n} := by
  apply measurableSet_fixedGridAnalyticCOVCore_of_determinant_primitives
    data hclean alpha n hjoint hsourceSlice
  exact measurableSet_projection_fixedGridDeterminantOscillationFailure_of_jointContinuous
    data hclean alpha hjoint n

end
end VPSP.P2NSRSMovingCentreDeterminantLayers20260925

#print axioms VPSP.P2NSRSMovingCentreDeterminantLayers20260925.isClosed_forall_mem_ball_abs_ge_of_jointContinuous
#print axioms VPSP.P2NSRSMovingCentreDeterminantLayers20260925.measurableSet_exists_mem_ball_abs_sub_ge_of_jointContinuous
#print axioms VPSP.P2NSRSMovingCentreDeterminantLayers20260925.isClosed_fixedGridDeterminantLowerLayer_of_jointContinuous
#print axioms VPSP.P2NSRSMovingCentreDeterminantLayers20260925.measurableSet_fixedGridDeterminantOscillationFailureRelation_of_jointContinuous
#print axioms VPSP.P2NSRSMovingCentreDeterminantLayers20260925.measurableSet_projection_fixedGridDeterminantOscillationFailure_of_jointContinuous
#print axioms VPSP.P2NSRSMovingCentreDeterminantLayers20260925.fixedGridDeterminantOscillationLayer_eq_compl_projection_failure
#print axioms VPSP.P2NSRSMovingCentreDeterminantLayers20260925.measurableSet_fixedGridDeterminantOscillationLayer_iff_projection_failure
#print axioms VPSP.P2NSRSMovingCentreDeterminantLayers20260925.measurableSet_fixedGridDeterminantOscillationLayer_of_jointContinuous
#print axioms VPSP.P2NSRSMovingCentreDeterminantLayers20260925.isFixedGridAnalyticCOVCore_iff_sourceSlice_lower_oscillation
#print axioms VPSP.P2NSRSMovingCentreDeterminantLayers20260925.measurableSet_fixedGridAnalyticCOVCore_of_determinant_primitives
#print axioms VPSP.P2NSRSMovingCentreDeterminantLayers20260925.measurableSet_fixedGridAnalyticCOVCore_of_jointContinuous
