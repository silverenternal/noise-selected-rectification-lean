import Research.NoiseSelectedRectification.P2NSRSMovingCentreSourceSliceLayers20260925

/-!
# Quantitative replacement for the moving selected-source graph

Pointwise open chart sources do not imply an open centre--point incidence
graph.  This file gives a checked counterexample and a sufficient replacement:
a positive continuous radius whose moving balls lie in the literal selected
IFT sources.  The resulting quantitative source graph is open and its fixed
grid condition constructs the exact existing COV certificate.
-/

namespace VPSP.N1MovingCentreQuantitativeSource20260925

open MeasureTheory Set Topology Metric
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSLocalCOVCell VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSFixedGridCOVValidityLayers20260925

noncomputable section

/-- A concrete family of open real fibres, each containing its centre, whose
joint incidence graph is not open. -/
def pointwiseOpenNonopenGraphFibre (x : ℝ) : Set ℝ :=
  if x = 0 then ball 0 1 else ball x (|x| / 2)

theorem isOpen_pointwiseOpenNonopenGraphFibre (x : ℝ) :
    IsOpen (pointwiseOpenNonopenGraphFibre x) := by
  unfold pointwiseOpenNonopenGraphFibre
  split <;> exact isOpen_ball

theorem center_mem_pointwiseOpenNonopenGraphFibre (x : ℝ) :
    x ∈ pointwiseOpenNonopenGraphFibre x := by
  unfold pointwiseOpenNonopenGraphFibre
  by_cases hx : x = 0
  · simp [hx]
  · simp [hx, abs_pos.mpr hx]

theorem not_isOpen_pointwiseOpenNonopenGraph :
    ¬ IsOpen {p : ℝ × ℝ | p.2 ∈ pointwiseOpenNonopenGraphFibre p.1} := by
  intro hopen
  let diagonalProbe : ℝ → ℝ × ℝ := fun x => (x, 0)
  have hprobe : Continuous diagonalProbe := continuous_id.prodMk continuous_const
  have hpre : IsOpen (diagonalProbe ⁻¹'
      {p : ℝ × ℝ | p.2 ∈ pointwiseOpenNonopenGraphFibre p.1}) :=
    hopen.preimage hprobe
  have heq : diagonalProbe ⁻¹'
      {p : ℝ × ℝ | p.2 ∈ pointwiseOpenNonopenGraphFibre p.1} = ({0} : Set ℝ) := by
    ext x
    constructor
    · intro hx
      change 0 ∈ pointwiseOpenNonopenGraphFibre x at hx
      by_contra hne
      have hne0 : x ≠ 0 := by simpa using hne
      rw [pointwiseOpenNonopenGraphFibre, if_neg hne0, mem_ball, Real.dist_eq] at hx
      have habs : 0 < |x| := abs_pos.mpr hne0
      simp only [zero_sub, abs_neg] at hx
      linarith
    · intro hx
      have hx0 : x = 0 := by simpa using hx
      subst x
      simp [diagonalProbe, pointwiseOpenNonopenGraphFibre]
  rw [heq] at hpre
  rw [Metric.isOpen_singleton_iff] at hpre
  obtain ⟨ε, hε, hsingle⟩ := hpre
  have hdist : dist (ε / 2) (0 : ℝ) < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  have hz := hsingle (ε / 2) hdist
  linarith

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- A jointly usable quantitative minorant of the literal selected IFT
sources on one stratum. -/
structure ContinuousRankSelectedChartSourceRadius
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι) where
  radius : data.stratum alpha → ℝ
  continuous_radius : Continuous radius
  radius_pos : ∀ x, 0 < radius x
  ball_subset_source : ∀ x : data.stratum alpha,
    ball (x : NSRSAmbient d) (radius x) ⊆
    (rankSelectedOrthogonalProductChart data.forward
      (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)).source

/-- The canonical moving-ball graph associated with a quantitative source
radius. -/
def quantitativeRankSelectedChartSourceGraph
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι)
    (R : ContinuousRankSelectedChartSourceRadius data hclean alpha) :
    Set (data.stratum alpha × NSRSAmbient d) :=
  {p | dist p.2 (p.1 : NSRSAmbient d) < R.radius p.1}

theorem isOpen_quantitativeRankSelectedChartSourceGraph
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι)
    (R : ContinuousRankSelectedChartSourceRadius data hclean alpha) :
    IsOpen (quantitativeRankSelectedChartSourceGraph data hclean alpha R) := by
  exact isOpen_lt
    (continuous_snd.dist (continuous_subtype_val.comp continuous_fst))
    (R.continuous_radius.comp continuous_fst)

theorem quantitativeRankSelectedChartSourceGraph_subset_selectedSourceGraph
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι)
    (R : ContinuousRankSelectedChartSourceRadius data hclean alpha) :
    quantitativeRankSelectedChartSourceGraph data hclean alpha R ⊆
      VPSP.P2NSRSMovingCentreSourceSliceLayers20260925.rankSelectedChartSourceGraph
        data hclean alpha := by
  intro p hp
  exact R.ball_subset_source p.1 hp

/-- Centres whose reciprocal fixed-grid radius fits inside the continuous
source radius. -/
def QuantitativeFixedGridSourceLayer
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι)
    (R : ContinuousRankSelectedChartSourceRadius data hclean alpha)
    (n : ℕ) : Set (data.stratum alpha) :=
  {x | 1 / ((n : ℝ) + 1) ≤ R.radius x}

theorem isClosed_quantitativeFixedGridSourceLayer
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι)
    (R : ContinuousRankSelectedChartSourceRadius data hclean alpha)
    (n : ℕ) :
    IsClosed (QuantitativeFixedGridSourceLayer data hclean alpha R n) := by
  exact isClosed_le continuous_const R.continuous_radius

theorem fixedGrid_source_subset_of_mem_quantitativeLayer
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι)
    (R : ContinuousRankSelectedChartSourceRadius data hclean alpha)
    (n : ℕ) (x : data.stratum alpha)
    (hx : x ∈ QuantitativeFixedGridSourceLayer data hclean alpha R n) :
    localCOVCellSource (x : NSRSAmbient d) (1 / ((n : ℝ) + 1)) ⊆
      (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)).source := by
  intro z hz
  exact R.ball_subset_source x (ball_subset_ball hx hz)

/-- The quantitative source clause feeds the literal existing fixed-grid
certificate.  All non-source analytic clauses remain exactly those of the
current certificate. -/
theorem isReciprocalGridCanonicalOwnedCOVCell_of_quantitativeSource
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι)
    (R : ContinuousRankSelectedChartSourceRadius data hclean alpha)
    (n : ℕ) (x : data.stratum alpha)
    (hsource : x ∈ QuantitativeFixedGridSourceLayer data hclean alpha R n)
    (hlower : ∀ z ∈ localCOVCellSource (x : NSRSAmbient d) (1 / ((n : ℝ) + 1)),
      1 / ((n : ℝ) + 1) ≤
        |(localCOVCellDerivative data hclean (x : NSRSAmbient d)
          (canonicalTargetToAmbient data hclean x) z).det|)
    (hosc : ∀ z ∈ localCOVCellSource (x : NSRSAmbient d) (1 / ((n : ℝ) + 1)),
      |(localCOVCellDerivative data hclean (x : NSRSAmbient d)
          (canonicalTargetToAmbient data hclean x) z).det -
        (localCOVCellDerivative data hclean (x : NSRSAmbient d)
          (canonicalTargetToAmbient data hclean x) x).det| < 1)
    (hslice : ∀ z ∈ localCOVCellSource
        (x : NSRSAmbient d) (1 / ((n : ℝ) + 1)),
      z ∈ data.stratum alpha ↔
        rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) z ∈
          ({VPSP.P1ProjectedDerivativeRankChart.derivativeRangeProjection
              (fderiv ℝ data.forward (x : NSRSAmbient d))
              (data.forward (x : NSRSAmbient d))} ×ˢ Set.univ))
    (howner : x ∈ FixedGridTargetOwnershipLayer data alpha n) :
    IsReciprocalGridCanonicalOwnedCOVCell data hclean alpha x n := by
  apply (isReciprocalGridCanonicalOwnedCOVCell_iff_analyticCore_and_ownership
    data hclean alpha x n).2
  exact ⟨⟨fixedGrid_source_subset_of_mem_quantitativeLayer
    data hclean alpha R n x hsource, hlower, hosc, hslice⟩, howner⟩

#print axioms not_isOpen_pointwiseOpenNonopenGraph
#print axioms isOpen_quantitativeRankSelectedChartSourceGraph
#print axioms fixedGrid_source_subset_of_mem_quantitativeLayer
#print axioms isReciprocalGridCanonicalOwnedCOVCell_of_quantitativeSource

end
end VPSP.N1MovingCentreQuantitativeSource20260925
