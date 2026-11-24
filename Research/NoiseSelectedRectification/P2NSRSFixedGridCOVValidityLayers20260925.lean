import Research.NoiseSelectedRectification.P2NSRSFullCOVCertificateLayerBoundary

/-!
# Fixed-grid local-COV validity layers

This file separates the automatic and genuinely moving-centre parts of the
full reciprocal-grid canonical COV certificate.  At a fixed grid index,
positivity, source measurability, chart measurability, the derivative clause,
and injectivity from source inclusion require no descriptive-set hypothesis.

The literal target-ownership clause is also a closed centre layer by itself:
for any set `s`, the centres whose fixed-radius open ball is contained in `s`
form a closed set.  Thus arbitrary measurable stratum membership is not the
obstruction in that clause.  The remaining analytic moving-centre relation is
isolated exactly; proving its Borelness still requires joint control of the
canonical chart and its derivative.
-/

namespace VPSP.P2NSRSFixedGridCOVValidityLayers20260925

open MeasureTheory Set Topology
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P2NSRSCanonicalCellCover
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSFullCOVCertificateLayerBoundary

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- Centres of fixed-radius balls contained in an arbitrary set form a
closed set.  No measurability or closedness assumption on the target set is
needed. -/
theorem isClosed_ball_subset_centers
    {E : Type*} [PseudoMetricSpace E] (s : Set E) (r : ℝ) :
    IsClosed {x : E | Metric.ball x r ⊆ s} := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  simp only [mem_compl_iff, mem_setOf_eq] at hx ⊢
  rcases Set.not_subset.mp hx with ⟨z, hzx, hzs⟩
  have hr : 0 < r - dist z x := sub_pos.mpr (by simpa [dist_comm] using hzx)
  refine ⟨r - dist z x, hr, ?_⟩
  intro y hy
  rw [Metric.mem_ball] at hy
  apply Set.not_subset.mpr
  refine ⟨z, ?_, hzs⟩
  rw [Metric.mem_ball]
  calc
    dist z y ≤ dist z x + dist x y := dist_triangle z x y
    _ = dist z x + dist y x := by rw [dist_comm y x]
    _ < r := by linarith [hy]

/-- The centre-independent agreement set used by the literal ownership
clause of a canonical cell. -/
def targetOwnershipAgreementSet
    (data : NSRSFibreSkeleton d m ι) (alpha : ι) : Set (NSRSAmbient d) :=
  {z | data.forward z = data.target ↔ z ∈ data.stratum alpha}

/-- The fixed-grid layer of centres whose whole source ball recognizes the
literal target fibre as the chosen stratum. -/
def FixedGridTargetOwnershipLayer
    (data : NSRSFibreSkeleton d m ι) (alpha : ι) (n : ℕ) :
    Set (data.stratum alpha) :=
  {x | ∀ z ∈ localCOVCellSource (x : NSRSAmbient d) (1 / ((n : ℝ) + 1)),
    data.forward z = data.target ↔ z ∈ data.stratum alpha}

/-- The literal ownership validity layer is closed on the stratum subtype.
This conclusion uses only the fixed reciprocal radius and the current F-side
forward map and literal stratum; it introduces no atlas or external radius. -/
theorem isClosed_fixedGridTargetOwnershipLayer
    (data : NSRSFibreSkeleton d m ι) (alpha : ι) (n : ℕ) :
    IsClosed (FixedGridTargetOwnershipLayer data alpha n) := by
  let r : ℝ := 1 / ((n : ℝ) + 1)
  have hclosed : IsClosed
      {x : NSRSAmbient d | Metric.ball x r ⊆ targetOwnershipAgreementSet data alpha} :=
    isClosed_ball_subset_centers (targetOwnershipAgreementSet data alpha) r
  have hpre : IsClosed ((fun x : data.stratum alpha =>
      (x : NSRSAmbient d)) ⁻¹'
        {x : NSRSAmbient d |
          Metric.ball x r ⊆ targetOwnershipAgreementSet data alpha}) :=
    IsClosed.preimage continuous_subtype_val hclosed
  change IsClosed {x : data.stratum alpha |
    ∀ z ∈ Metric.ball (x : NSRSAmbient d) r,
      data.forward z = data.target ↔ z ∈ data.stratum alpha}
  simpa only [targetOwnershipAgreementSet, Set.subset_def,
    Set.preimage_setOf_eq, Set.mem_setOf_eq] using hpre

/-- The nonautomatic moving-centre analytic part of a fixed reciprocal-grid
certificate.  It contains exactly source inclusion, the two determinant
bounds, and moving chart slice recognition. -/
def IsFixedGridAnalyticCOVCore
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (alpha : ι) (x : data.stratum alpha) (n : ℕ) : Prop :=
  let r : ℝ := 1 / ((n : ℝ) + 1)
  localCOVCellSource (x : NSRSAmbient d) r ⊆
      (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)).source ∧
    (∀ z ∈ localCOVCellSource (x : NSRSAmbient d) r,
      r ≤ |(localCOVCellDerivative data hclean (x : NSRSAmbient d)
        (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)) z).det|) ∧
    (∀ z ∈ localCOVCellSource (x : NSRSAmbient d) r,
      |(localCOVCellDerivative data hclean (x : NSRSAmbient d)
        (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)) z).det -
        (localCOVCellDerivative data hclean (x : NSRSAmbient d)
          (canonicalTargetToAmbient data hclean (x : NSRSAmbient d))
          (x : NSRSAmbient d)).det| < 1) ∧
    (∀ z ∈ localCOVCellSource (x : NSRSAmbient d) r,
      z ∈ data.stratum alpha ↔
        rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) z ∈
          ({derivativeRangeProjection
              (fderiv ℝ data.forward (x : NSRSAmbient d))
              (data.forward (x : NSRSAmbient d))} ×ˢ Set.univ))

/-- Exact reduction of the full fixed-grid certificate: all other fields are
automatic from the current C2/F-side definitions. -/
theorem isReciprocalGridCanonicalOwnedCOVCell_iff_analyticCore_and_ownership
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (alpha : ι) (x : data.stratum alpha) (n : ℕ) :
    IsReciprocalGridCanonicalOwnedCOVCell data hclean alpha x n ↔
      IsFixedGridAnalyticCOVCore data hclean alpha x n ∧
        x ∈ FixedGridTargetOwnershipLayer data alpha n := by
  let r : ℝ := 1 / ((n : ℝ) + 1)
  have hr : 0 < r := by
    dsimp [r]
    positivity
  constructor
  · intro h
    rcases h with ⟨_hr, _hc, hsource, _hmeas, _hinj, _hchart,
      _hderiv, hdet, hosc, hslice, htarget⟩
    exact ⟨⟨hsource, hdet, hosc, hslice⟩, htarget⟩
  · rintro ⟨⟨hsource, hdet, hosc, hslice⟩, htarget⟩
    change IsCanonicalOwnedCOVCell data hclean alpha x r r
    refine ⟨hr, hr, hsource, localCOVCellSource_measurable _ _, ?_, ?_, ?_,
      hdet, hosc, hslice, htarget⟩
    · exact localCOVCellChart_injOn_of_source_subset data hclean
        (x : NSRSAmbient d) (canonicalTargetToAmbient data hclean x)
        (localCOVCellSource (x : NSRSAmbient d) r) hsource
    · exact localCOVCellChart_measurable data hclean
        (x : NSRSAmbient d) (canonicalTargetToAmbient data hclean x)
    · intro z hz
      exact localCOVCell_hasFDerivWithinAt data hclean
        (x : NSRSAmbient d) z (canonicalTargetToAmbient data hclean x)
        (localCOVCellSource (x : NSRSAmbient d) r)

/-- If the remaining analytic core layers are Borel, then the complete fixed
grid certificate layers are Borel.  The ownership conjunct contributes only
an intersection with the closed layer proved above. -/
theorem hasBorelReciprocalGridCanonicalOwnedCOVCellLayers_of_analyticCore
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι)
    (hanalytic : ∀ n, MeasurableSet {x : data.stratum alpha |
      IsFixedGridAnalyticCOVCore data hclean alpha x n}) :
    HasBorelReciprocalGridCanonicalOwnedCOVCellLayers data hclean alpha := by
  intro n
  have heq : {x : data.stratum alpha |
      IsReciprocalGridCanonicalOwnedCOVCell data hclean alpha x n} =
      {x : data.stratum alpha |
        IsFixedGridAnalyticCOVCore data hclean alpha x n} ∩
        FixedGridTargetOwnershipLayer data alpha n := by
    ext x
    exact isReciprocalGridCanonicalOwnedCOVCell_iff_analyticCore_and_ownership
      data hclean alpha x n
  rw [heq]
  exact (hanalytic n).inter
    (isClosed_fixedGridTargetOwnershipLayer data alpha n).measurableSet

/-- The least valid grid index is measurable once only the isolated analytic
core layers are known Borel. -/
theorem measurable_reciprocalGridCanonicalOwnedCOVCellIndex_of_analyticCore
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (alpha : ι)
    (hanalytic : ∀ n, MeasurableSet {x : data.stratum alpha |
      IsFixedGridAnalyticCOVCore data hclean alpha x n}) :
    Measurable (reciprocalGridCanonicalOwnedCOVCellIndex
      data hclean howner alpha) := by
  exact measurable_reciprocalGridCanonicalOwnedCOVCellIndex_of_borel_layers
    data hclean howner alpha
      (hasBorelReciprocalGridCanonicalOwnedCOVCellLayers_of_analyticCore
        data hclean alpha hanalytic)

/-- The graph of the selected source balls over one stratum. -/
def selectedReciprocalGridCanonicalOwnedCOVCellSourceGraph
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (alpha : ι) : Set (data.stratum alpha × NSRSAmbient d) :=
  {p | p.2 ∈ reciprocalGridCanonicalOwnedCOVCellSource
    data hclean howner alpha p.1}

/-- Under the reduced analytic-layer premise, the varying selected source
balls have a Borel centre--point incidence graph.  This is the measurable
set-valued interface needed by the promoted second-stage allocation; it is derived from the
same reciprocal-grid selector and adds no radius field. -/
theorem measurableSet_selectedReciprocalGridCanonicalOwnedCOVCellSourceGraph_of_analyticCore
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (alpha : ι)
    (hanalytic : ∀ n, MeasurableSet {x : data.stratum alpha |
      IsFixedGridAnalyticCOVCore data hclean alpha x n}) :
    MeasurableSet
      (selectedReciprocalGridCanonicalOwnedCOVCellSourceGraph
        data hclean howner alpha) := by
  let radius : data.stratum alpha → ℝ := fun x =>
    1 / ((reciprocalGridCanonicalOwnedCOVCellIndex
      data hclean howner alpha x : ℝ) + 1)
  have hradius : Measurable radius :=
    measurable_reciprocalGridCanonicalOwnedCOVCellRadius_of_borel_layers
      data hclean howner alpha
        (hasBorelReciprocalGridCanonicalOwnedCOVCellLayers_of_analyticCore
          data hclean alpha hanalytic)
  have hdist : Measurable (fun p : data.stratum alpha × NSRSAmbient d =>
      dist p.2 (p.1 : NSRSAmbient d)) :=
    (continuous_snd.dist (continuous_subtype_val.comp continuous_fst)).measurable
  change MeasurableSet {p : data.stratum alpha × NSRSAmbient d |
    dist p.2 (p.1 : NSRSAmbient d) < radius p.1}
  exact measurableSet_lt hdist (hradius.comp measurable_fst)

end
end VPSP.P2NSRSFixedGridCOVValidityLayers20260925

#print axioms VPSP.P2NSRSFixedGridCOVValidityLayers20260925.isClosed_ball_subset_centers
#print axioms VPSP.P2NSRSFixedGridCOVValidityLayers20260925.isClosed_fixedGridTargetOwnershipLayer
#print axioms VPSP.P2NSRSFixedGridCOVValidityLayers20260925.isReciprocalGridCanonicalOwnedCOVCell_iff_analyticCore_and_ownership
#print axioms VPSP.P2NSRSFixedGridCOVValidityLayers20260925.hasBorelReciprocalGridCanonicalOwnedCOVCellLayers_of_analyticCore
#print axioms VPSP.P2NSRSFixedGridCOVValidityLayers20260925.measurable_reciprocalGridCanonicalOwnedCOVCellIndex_of_analyticCore
#print axioms VPSP.P2NSRSFixedGridCOVValidityLayers20260925.measurableSet_selectedReciprocalGridCanonicalOwnedCOVCellSourceGraph_of_analyticCore
