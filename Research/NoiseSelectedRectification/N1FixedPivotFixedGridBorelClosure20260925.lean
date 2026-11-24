import Research.NoiseSelectedRectification.N1FixedPivotCanonicalDeterminantIdentification20260925

/-!
# Fixed-pivot closure of the fixed-grid Borel certificate

This file restricts the literal reciprocal-grid certificate to one existing
stratum/pivot piece.  On that piece the range projection and the canonical
local-COV determinant are already jointly continuous.  Consequently the
only remaining moving-centre input is openness of the graph of the existing
rank-selected chart sources.
-/

namespace VPSP.N1FixedPivotFixedGridBorelClosure20260925

open MeasureTheory Set Topology
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSFixedGridCOVValidityLayers20260925
open VPSP.P2NSRSMovingCentreDeterminantLayers20260925
open VPSP.P2NSRSMovingCentreSourceSliceLayers20260925
open VPSP.P2NSRSFixedPivotRangeProjection20260925
open VPSP.N1FixedPivotCanonicalDeterminantContinuity20260925
open VPSP.N1FixedPivotCanonicalDeterminantIdentification20260925

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- The graph of the literal selected IFT sources, restricted only in its
centre coordinate to one existing stratum/pivot piece. -/
def fixedPivotRankSelectedChartSourceGraph
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι)
    (I : Finset (Fin m)) :
    Set (StratumPivotPiece data alpha I × NSRSAmbient d) :=
  {p | p.2 ∈ (rankSelectedOrthogonalProductChart data.forward
    (hclean.1.of_le (by norm_num)) (p.1 : NSRSAmbient d)).source}

/-- This is the sole moving-centre hypothesis in the fixed-pivot closure. -/
def HasOpenFixedPivotRankSelectedChartSourceGraph
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι)
    (I : Finset (Fin m)) : Prop :=
  IsOpen (fixedPivotRankSelectedChartSourceGraph data hclean alpha I)

theorem measurableSet_fixedPivotSourceInclusionLayer
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι)
    (I : Finset (Fin m))
    (hsource : HasOpenFixedPivotRankSelectedChartSourceGraph
      data hclean alpha I) (n : ℕ) :
    MeasurableSet {x : StratumPivotPiece data alpha I |
      localCOVCellSource (x : NSRSAmbient d) (1 / ((n : ℝ) + 1)) ⊆
        (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)).source} := by
  let r : ℝ := 1 / ((n : ℝ) + 1)
  have hfailure := measurableSet_exists_mem_ball_and_mem_closed_of_proper
    (X := StratumPivotPiece data alpha I) (E := NSRSAmbient d)
    (0 : NSRSAmbient d)
    (fun x : StratumPivotPiece data alpha I => (x : NSRSAmbient d))
    continuous_subtype_val
    (fixedPivotRankSelectedChartSourceGraph data hclean alpha I)ᶜ
    hsource.isClosed_compl r
  have heq : {x : StratumPivotPiece data alpha I |
      localCOVCellSource (x : NSRSAmbient d) r ⊆
        (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)).source} =
      {x : StratumPivotPiece data alpha I | ∃ z : NSRSAmbient d,
        dist z (x : NSRSAmbient d) < r ∧
        (x, z) ∈
          (fixedPivotRankSelectedChartSourceGraph data hclean alpha I)ᶜ}ᶜ := by
    ext x
    constructor
    · intro hx hfail
      rcases hfail with ⟨z, hz, hzbad⟩
      exact hzbad (hx hz)
    · intro hx z hz
      by_contra hzsource
      exact hx ⟨z, hz, hzsource⟩
  rw [heq]
  exact hfailure.compl

theorem continuous_fixedPivotFrozenRangeProjection
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι)
    (I : Finset (Fin m)) :
    Continuous (fun p : StratumPivotPiece data alpha I × NSRSAmbient d =>
      frozenRangeProjectionValue data p.1 p.2) := by
  have hpivot : Continuous (fun p : StratumPivotPiece data alpha I ×
      NSRSAmbient d => (p.1.toPivot, p.2)) :=
    ((continuous_subtype_val.comp continuous_fst).subtype_mk
      (fun p => p.1.property.2)).prodMk continuous_snd
  have h := (continuous_fixedPivot_frozenRangeProjectionValue data.forward
      (hclean.1.of_le (by norm_num)) I).comp hpivot
  exact h.congr fun p => rfl

theorem measurableSet_fixedPivotProjectedCompatibilityLayer
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι)
    (I : Finset (Fin m)) (n : ℕ) :
    MeasurableSet {x : StratumPivotPiece data alpha I |
      x.toStratum ∈ FixedGridProjectedCompatibilityLayer data alpha n} := by
  let r : ℝ := 1 / ((n : ℝ) + 1)
  have hfailure :=
    measurableSet_exists_mem_ball_projected_eq_value_ne_of_jointContinuous
      (X := StratumPivotPiece data alpha I) (E := NSRSAmbient d)
      (F := NSRSAmbient m) (G := NSRSAmbient m)
      (0 : NSRSAmbient d)
      (fun x : StratumPivotPiece data alpha I => (x : NSRSAmbient d))
      continuous_subtype_val
      (fun p : StratumPivotPiece data alpha I × NSRSAmbient d =>
        frozenRangeProjectionValue data p.1 p.2)
      (continuous_fixedPivotFrozenRangeProjection data hclean alpha I)
      data.forward hclean.1.continuous r
  have heq : {x : StratumPivotPiece data alpha I |
      x.toStratum ∈ FixedGridProjectedCompatibilityLayer data alpha n} =
      {x : StratumPivotPiece data alpha I | ∃ z : NSRSAmbient d,
        dist z (x : NSRSAmbient d) < r ∧
        frozenRangeProjectionValue data x z =
          frozenRangeProjectionValue data x x ∧
        data.forward z ≠ data.forward x}ᶜ := by
    ext x
    simp only [mem_setOf_eq, mem_compl_iff]
    change (∀ z ∈ Metric.ball (x : NSRSAmbient d) r,
      frozenRangeProjectionValue data x z =
          frozenRangeProjectionValue data x x →
        data.forward z = data.forward x) ↔ _
    constructor
    · intro h hbad
      rcases hbad with ⟨z, hz, hp, hf⟩
      exact hf (h z hz hp)
    · intro h z hz hp
      by_contra hf
      exact h ⟨z, hz, hp, hf⟩
  rw [heq]
  exact hfailure.compl

theorem isClosed_fixedPivotDeterminantLowerLayer
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι)
    (I : Finset (Fin m)) (n : ℕ) :
    IsClosed {x : StratumPivotPiece data alpha I |
      x.toStratum ∈ FixedGridDeterminantLowerLayer data hclean alpha n} := by
  let r : ℝ := 1 / ((n : ℝ) + 1)
  change IsClosed {x : StratumPivotPiece data alpha I |
    ∀ z ∈ Metric.ball (x : NSRSAmbient d) r,
      r ≤ |restrictedCanonicalLocalCOVDeterminant
        data hclean alpha I (x, z)|}
  exact isClosed_forall_mem_ball_abs_ge_of_jointContinuous
    (fun x : StratumPivotPiece data alpha I => (x : NSRSAmbient d))
    continuous_subtype_val
    (restrictedCanonicalLocalCOVDeterminant data hclean alpha I)
    (continuous_restrictedCanonicalLocalCOVDeterminant
      data hclean alpha I) r r

theorem measurableSet_fixedPivotDeterminantOscillationLayer
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι)
    (I : Finset (Fin m)) (n : ℕ) :
    MeasurableSet {x : StratumPivotPiece data alpha I |
      x.toStratum ∈ FixedGridDeterminantOscillationLayer
        data hclean alpha n} := by
  let r : ℝ := 1 / ((n : ℝ) + 1)
  let J := restrictedCanonicalLocalCOVDeterminant data hclean alpha I
  have hfailure :=
    measurableSet_exists_mem_ball_abs_sub_ge_of_jointContinuous
      (X := StratumPivotPiece data alpha I) (E := NSRSAmbient d)
      (0 : NSRSAmbient d)
      (fun x : StratumPivotPiece data alpha I => (x : NSRSAmbient d))
      continuous_subtype_val J
      (continuous_restrictedCanonicalLocalCOVDeterminant
        data hclean alpha I) r 1
  have heq : {x : StratumPivotPiece data alpha I |
      x.toStratum ∈ FixedGridDeterminantOscillationLayer
        data hclean alpha n} =
      {x : StratumPivotPiece data alpha I | ∃ z : NSRSAmbient d,
        dist z (x : NSRSAmbient d) < r ∧
        1 ≤ |J (x, z) - J (x, (x : NSRSAmbient d))|}ᶜ := by
    ext x
    simp only [mem_setOf_eq, mem_compl_iff]
    change (∀ z ∈ Metric.ball (x : NSRSAmbient d) r,
      |J (x, z) - J (x, (x : NSRSAmbient d))| < 1) ↔ _
    constructor
    · intro h hbad
      rcases hbad with ⟨z, hz, hge⟩
      exact (not_le_of_gt (h z hz)) hge
    · intro h z hz
      exact lt_of_not_ge fun hge => h ⟨z, hz, hge⟩
  rw [heq]
  exact hfailure.compl

theorem measurableSet_fixedPivotTargetOwnershipLayer
    (data : NSRSFibreSkeleton d m ι) (alpha : ι)
    (I : Finset (Fin m)) (n : ℕ) :
    MeasurableSet {x : StratumPivotPiece data alpha I |
      x.toStratum ∈ FixedGridTargetOwnershipLayer data alpha n} := by
  exact (isClosed_fixedGridTargetOwnershipLayer data alpha n).preimage
    ((continuous_subtype_val).subtype_mk (fun x => x.property.1)) |>.measurableSet

/-- On a literal fixed stratum/pivot piece, every part of the full existing
reciprocal-grid certificate layer is Borel once the moving graph of the
existing chart sources is open.  Projection and determinant continuity are
conclusions, not premises. -/
theorem measurableSet_fixedPivotFullReciprocalGridCertificateLayer
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι)
    (I : Finset (Fin m))
    (hsource : HasOpenFixedPivotRankSelectedChartSourceGraph
      data hclean alpha I) (n : ℕ) :
    MeasurableSet {x : StratumPivotPiece data alpha I |
      IsReciprocalGridCanonicalOwnedCOVCell
        data hclean alpha x.toStratum n} := by
  let sourceLayer : Set (StratumPivotPiece data alpha I) :=
    {x | localCOVCellSource (x : NSRSAmbient d) (1 / ((n : ℝ) + 1)) ⊆
      (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)).source}
  let ownerLayer : Set (StratumPivotPiece data alpha I) :=
    {x | x.toStratum ∈ FixedGridTargetOwnershipLayer data alpha n}
  let compatibilityLayer : Set (StratumPivotPiece data alpha I) :=
    {x | x.toStratum ∈ FixedGridProjectedCompatibilityLayer data alpha n}
  let lowerLayer : Set (StratumPivotPiece data alpha I) :=
    {x | x.toStratum ∈ FixedGridDeterminantLowerLayer data hclean alpha n}
  let oscillationLayer : Set (StratumPivotPiece data alpha I) :=
    {x | x.toStratum ∈ FixedGridDeterminantOscillationLayer data hclean alpha n}
  have hsourceMeas : MeasurableSet sourceLayer :=
    measurableSet_fixedPivotSourceInclusionLayer
      data hclean alpha I hsource n
  have hownerMeas : MeasurableSet ownerLayer :=
    measurableSet_fixedPivotTargetOwnershipLayer data alpha I n
  have hcompatMeas : MeasurableSet compatibilityLayer :=
    measurableSet_fixedPivotProjectedCompatibilityLayer
      data hclean alpha I n
  have hlowerMeas : MeasurableSet lowerLayer :=
    (isClosed_fixedPivotDeterminantLowerLayer
      data hclean alpha I n).measurableSet
  have hoscMeas : MeasurableSet oscillationLayer :=
    measurableSet_fixedPivotDeterminantOscillationLayer
      data hclean alpha I n
  have heq : {x : StratumPivotPiece data alpha I |
      IsReciprocalGridCanonicalOwnedCOVCell
        data hclean alpha x.toStratum n} =
      sourceLayer ∩ ownerLayer ∩ compatibilityLayer ∩
        lowerLayer ∩ oscillationLayer := by
    ext x
    simp only [mem_setOf_eq, mem_inter_iff]
    constructor
    · intro h
      rw [isReciprocalGridCanonicalOwnedCOVCell_iff_analyticCore_and_ownership,
        isFixedGridAnalyticCOVCore_iff_sourceSlice_lower_oscillation] at h
      rcases h with ⟨⟨⟨hsource', hslice⟩, hlower, hosc⟩, howner⟩
      have hcompat : x.toStratum ∈
          FixedGridProjectedCompatibilityLayer data alpha n := by
        apply (fixedBall_projectedCompatibility_iff_no_false_projectedEquality
          data x (1 / ((n : ℝ) + 1))).1
        exact (fixedBall_sliceRecognition_iff_projectedCompatibility_of_ownership
          data hclean alpha x.toStratum (1 / ((n : ℝ) + 1)) howner).1 hslice
      exact ⟨⟨⟨⟨hsource', howner⟩, hcompat⟩, hlower⟩, hosc⟩
    · rintro ⟨⟨⟨⟨hsource', howner⟩, hcompat⟩, hlower⟩, hosc⟩
      have hslice : ∀ z ∈ localCOVCellSource
          (x : NSRSAmbient d) (1 / ((n : ℝ) + 1)),
          z ∈ data.stratum alpha ↔
            rankSelectedOrthogonalProductChart data.forward
              (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) z ∈
              ({VPSP.P1ProjectedDerivativeRankChart.derivativeRangeProjection
                  (fderiv ℝ data.forward (x : NSRSAmbient d))
                  (data.forward (x : NSRSAmbient d))} ×ˢ Set.univ) := by
        apply (fixedBall_sliceRecognition_iff_projectedCompatibility_of_ownership
          data hclean alpha x.toStratum (1 / ((n : ℝ) + 1)) howner).2
        exact (fixedBall_projectedCompatibility_iff_no_false_projectedEquality
          data x (1 / ((n : ℝ) + 1))).2 hcompat
      rw [isReciprocalGridCanonicalOwnedCOVCell_iff_analyticCore_and_ownership,
        isFixedGridAnalyticCOVCore_iff_sourceSlice_lower_oscillation]
      exact ⟨⟨⟨hsource', hslice⟩, hlower, hosc⟩, howner⟩
  rw [heq]
  exact (((hsourceMeas.inter hownerMeas).inter hcompatMeas).inter
    hlowerMeas).inter hoscMeas

/-- The literal existing least reciprocal-grid selector, restricted to the
same fixed stratum/pivot piece, is measurable under the same sole source
graph input. -/
theorem measurable_fixedPivotReciprocalGridCanonicalOwnedCOVCellIndex
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (alpha : ι) (I : Finset (Fin m))
    (hsource : HasOpenFixedPivotRankSelectedChartSourceGraph
      data hclean alpha I) :
    Measurable (fun x : StratumPivotPiece data alpha I =>
      reciprocalGridCanonicalOwnedCOVCellIndex
        data hclean howner alpha x.toStratum) := by
  classical
  change Measurable (fun x : StratumPivotPiece data alpha I => Nat.find
    (exists_reciprocalGridCanonicalOwnedCOVCell
      data hclean howner alpha x.toStratum))
  let p : StratumPivotPiece data alpha I → ℕ → Prop := fun x n =>
    IsReciprocalGridCanonicalOwnedCOVCell data hclean alpha x.toStratum n
  have hex : ∀ x, ∃ n, p x n := fun x =>
    exists_reciprocalGridCanonicalOwnedCOVCell
      data hclean howner alpha x.toStratum
  have hp : ∀ n, MeasurableSet {x | p x n} := fun n =>
    measurableSet_fixedPivotFullReciprocalGridCertificateLayer
      data hclean alpha I hsource n
  change Measurable (fun x => Nat.find (hex x))
  exact measurable_find
    (p := p) hex hp

end
end VPSP.N1FixedPivotFixedGridBorelClosure20260925

#print axioms VPSP.N1FixedPivotFixedGridBorelClosure20260925.continuous_fixedPivotFrozenRangeProjection
#print axioms VPSP.N1FixedPivotFixedGridBorelClosure20260925.measurableSet_fixedPivotFullReciprocalGridCertificateLayer
#print axioms VPSP.N1FixedPivotFixedGridBorelClosure20260925.measurable_fixedPivotReciprocalGridCanonicalOwnedCOVCellIndex
