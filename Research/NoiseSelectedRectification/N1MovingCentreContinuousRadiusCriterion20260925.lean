import Research.NoiseSelectedRectification.N1MovingCentreQuantitativeSource20260925

/-!
# Exact continuous-radius criterion for moving IFT sources

This file isolates the topological middleware needed by the moving-centre
source problem.  An open incidence graph containing the centre graph has a
canonical positive continuous inner radius, obtained from distance to its
closed complement.  Conversely, the concrete pointwise-open family from
`N1MovingCentreQuantitativeSource20260925` admits no positive continuous inner
radius.  Thus pointwise IFT sources cannot supply the desired radius without a
joint quantitative or joint-open input.
-/

namespace VPSP.N1MovingCentreContinuousRadiusCriterion20260925

open Set Topology Metric
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSMovingCentreSourceSliceLayers20260925
open VPSP.N1MovingCentreQuantitativeSource20260925

noncomputable section

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Distance-to-the-complement radius for an open moving incidence graph.
The `1` branch handles the (harmless) case in which the graph is universal. -/
def continuousInnerRadius (e : X → Y) (G : Set (X × Y)) (x : X) : ℝ := by
  classical
  exact if Gᶜ.Nonempty then infDist (x, e x) Gᶜ / 2 else 1

theorem continuous_continuousInnerRadius
    (e : X → Y) (he : Continuous e) (G : Set (X × Y)) :
    Continuous (continuousInnerRadius e G) := by
  classical
  unfold continuousInnerRadius
  by_cases hne : Gᶜ.Nonempty
  · simp only [hne, if_true]
    exact ((continuous_infDist_pt (Gᶜ)).comp
      (continuous_id.prodMk he)).div_const 2
  · simp only [hne, if_false]
    exact continuous_const

theorem continuousInnerRadius_pos
    (e : X → Y) (G : Set (X × Y)) (hG : IsOpen G)
    (hdiag : ∀ x, (x, e x) ∈ G) (x : X) :
    0 < continuousInnerRadius e G x := by
  classical
  unfold continuousInnerRadius
  by_cases hne : Gᶜ.Nonempty
  · simp only [hne, if_true]
    have hnot : (x, e x) ∉ Gᶜ := by simpa using hdiag x
    have hdist : 0 < infDist (x, e x) Gᶜ :=
      (hG.isClosed_compl.notMem_iff_infDist_pos hne).1 hnot
    positivity
  · simp only [hne, if_false]
    norm_num

theorem ball_continuousInnerRadius_subset
    (e : X → Y) (G : Set (X × Y))
    (x : X) :
    ball (e x) (continuousInnerRadius e G x) ⊆ {y | (x, y) ∈ G} := by
  classical
  intro y hy
  unfold continuousInnerRadius at hy
  by_cases hne : Gᶜ.Nonempty
  · simp only [hne, if_true] at hy
    have hhalf : infDist (x, e x) Gᶜ / 2 ≤ infDist (x, e x) Gᶜ := by
      have hnonneg : 0 ≤ infDist (x, e x) Gᶜ := infDist_nonneg
      linarith
    have hpair : (x, y) ∈ ball (x, e x) (infDist (x, e x) Gᶜ) := by
      rw [mem_ball, dist_prod_same_left]
      exact hy.trans_le hhalf
    exact (ball_infDist_compl_subset (s := G) (x := (x, e x))) hpair
  · by_contra hnot
    exact hne ⟨(x, y), hnot⟩

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- Joint openness of the literal selected-source graph is sufficient to
construct the exact positive continuous radius interface used downstream. -/
def continuousRankSelectedChartSourceRadiusOfOpenGraph
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι)
    (hgraph : HasOpenRankSelectedChartSourceGraph data hclean alpha) :
    ContinuousRankSelectedChartSourceRadius data hclean alpha where
  radius := continuousInnerRadius
    (fun x : data.stratum alpha => (x : NSRSAmbient d))
    (rankSelectedChartSourceGraph data hclean alpha)
  continuous_radius := continuous_continuousInnerRadius _ continuous_subtype_val _
  radius_pos := continuousInnerRadius_pos _ _ hgraph fun x =>
    mem_rankSelectedOrthogonalProductChart_source data.forward
      (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)
  ball_subset_source := fun x =>
    ball_continuousInnerRadius_subset
      (fun x : data.stratum alpha => (x : NSRSAmbient d))
      (rankSelectedChartSourceGraph data hclean alpha) x

/-- The pointwise-open counterexample has no positive continuous inner-radius
selection.  This strengthens failure of joint graph openness: merely knowing
that every selected source is open and contains its centre cannot construct
`ContinuousRankSelectedChartSourceRadius`. -/
theorem no_positive_continuous_innerRadius_pointwiseOpenNonopenGraph :
    ¬ ∃ r : ℝ → ℝ, Continuous r ∧ (∀ x, 0 < r x) ∧
      ∀ x, ball x (r x) ⊆ pointwiseOpenNonopenGraphFibre x := by
  rintro ⟨r, hr, hrpos, hrsub⟩
  have hr0 : 0 < r 0 := hrpos 0
  have hpreopen : IsOpen (r ⁻¹' Ioi (r 0 / 2)) :=
    isOpen_Ioi.preimage hr
  have hzero : (0 : ℝ) ∈ r ⁻¹' Ioi (r 0 / 2) := by
    change r 0 / 2 < r 0
    linarith
  rcases Metric.isOpen_iff.1 hpreopen 0 hzero with ⟨ε, hε, hball⟩
  let x : ℝ := min (r 0 / 4) (ε / 2)
  have hxpos : 0 < x := by
    dsimp [x]
    exact lt_min (by linarith) (half_pos hε)
  have hxeps : x < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  have hxr : x < r 0 / 2 := (min_le_left _ _).trans_lt (by linarith)
  have hxmem : x ∈ ball (0 : ℝ) ε := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hxpos]
    exact hxeps
  have hrx : r 0 / 2 < r x := hball hxmem
  have hzero_ball : (0 : ℝ) ∈ ball x (r x) := by
    rw [mem_ball, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hxpos]
    exact hxr.trans hrx
  have hzero_source := hrsub x hzero_ball
  rw [pointwiseOpenNonopenGraphFibre, if_neg (ne_of_gt hxpos), mem_ball,
    Real.dist_eq, zero_sub, abs_neg, abs_of_pos hxpos] at hzero_source
  linarith

#print axioms continuous_continuousInnerRadius
#print axioms continuousInnerRadius_pos
#print axioms ball_continuousInnerRadius_subset
#print axioms continuousRankSelectedChartSourceRadiusOfOpenGraph
#print axioms no_positive_continuous_innerRadius_pointwiseOpenNonopenGraph

end
end VPSP.N1MovingCentreContinuousRadiusCriterion20260925
