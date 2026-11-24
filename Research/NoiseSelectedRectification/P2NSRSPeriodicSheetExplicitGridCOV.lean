import Research.NoiseSelectedRectification.P2NSRSPeriodicSheetProductSaturation

/-!
# Explicit reciprocal-grid COV layers for the periodic sheet

This is a concrete N2 instance, not a result about the moving NSR-S
rank-selected chart.  The periodic sheet has a displayed global affine
normal/tangent coordinate: coordinate swap.  Its source balls of reciprocal
radius at most `1 / 2` stay inside the literal physical sheet owner.  The
resulting fixed-grid certificate relation is consequently either the whole
sheet parameter line or empty, so its Borelness is derived from the explicit
model data rather than assumed as a layer hypothesis.
-/

namespace VPSP.P2NSRSPeriodicSheetExplicitGridCOV

open MeasureTheory Metric Set
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSPeriodicSheetProductSaturation

noncomputable section

/-- The countable radius used by the explicit periodic-sheet certificate. -/
def periodicSheetGridRadius (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1)

/-- The displayed affine chart for this particular sheet. -/
def periodicSheetAffineCOVChart : ℝ × ℝ → ℝ × ℝ :=
  periodicSheetNormalTangentCoordinate

/-- A literal affine COV certificate on the periodic sheet.  Its chart is
the displayed coordinate swap, not the point-dependent NSR-S chart. -/
def IsPeriodicSheetExplicitGridCOVCertificate (s : ℝ) (n : ℕ) : Prop :=
  1 ≤ n ∧
  MeasurableSet (ball (periodicSheetPoint s) (periodicSheetGridRadius n)) ∧
  ball (periodicSheetPoint s) (periodicSheetGridRadius n) ⊆ periodicSheetTube ∧
  Set.InjOn periodicSheetAffineCOVChart
    (ball (periodicSheetPoint s) (periodicSheetGridRadius n)) ∧
  Measurable periodicSheetAffineCOVChart ∧
  Function.LeftInverse periodicSheetAffineCOVChart periodicSheetAffineCOVChart

theorem periodicSheetGridRadius_pos (n : ℕ) : 0 < periodicSheetGridRadius n := by
  unfold periodicSheetGridRadius
  positivity

theorem periodicSheetGridRadius_le_half {n : ℕ} (hn : 1 ≤ n) :
    periodicSheetGridRadius n ≤ 1 / 2 := by
  unfold periodicSheetGridRadius
  apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- The explicit reciprocal ball stays in the literal sheet tube.  This is
the model computation that discharges the certificate's physical-owner
clause. -/
theorem periodicSheetGrid_ball_subset_tube (s : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ball (periodicSheetPoint s) (periodicSheetGridRadius n) ⊆ periodicSheetTube := by
  intro z hz
  have hdist : dist z (periodicSheetPoint s) < periodicSheetGridRadius n :=
    Metric.mem_ball.mp hz
  rw [Prod.dist_eq, periodicSheetPoint] at hdist
  have hy_dist : dist z.2 0 < periodicSheetGridRadius n :=
    lt_of_le_of_lt (le_max_right _ _) hdist
  rw [Real.dist_eq] at hy_dist
  have hy : |z.2| < 1 / 2 :=
    lt_of_lt_of_le (by simpa using hy_dist) (periodicSheetGridRadius_le_half hn)
  exact ⟨mem_univ _, mem_Icc.mpr (abs_le.mp hy.le)⟩

theorem periodicSheetAffineCOVChart_injective : Function.Injective periodicSheetAffineCOVChart := by
  intro x y hxy
  exact Prod.ext (congrArg Prod.snd hxy) (congrArg Prod.fst hxy)

theorem measurable_periodicSheetAffineCOVChart : Measurable periodicSheetAffineCOVChart := by
  exact Measurable.prodMk measurable_snd measurable_fst

theorem periodicSheetAffineCOVChart_leftInverse :
    Function.LeftInverse periodicSheetAffineCOVChart periodicSheetAffineCOVChart := by
  intro q
  rfl

/-- Every allowed grid index yields the full explicit affine certificate,
with no closed-layer premise. -/
theorem periodicSheetExplicitGridCOVCertificate_of_one_le (s : ℝ) {n : ℕ}
    (hn : 1 ≤ n) : IsPeriodicSheetExplicitGridCOVCertificate s n := by
  refine ⟨hn, (Metric.isOpen_ball.measurableSet),
    periodicSheetGrid_ball_subset_tube s hn, periodicSheetAffineCOVChart_injective.injOn,
    measurable_periodicSheetAffineCOVChart, periodicSheetAffineCOVChart_leftInverse⟩

theorem periodicSheetExplicitGridCOVCertificate_iff (s : ℝ) (n : ℕ) :
    IsPeriodicSheetExplicitGridCOVCertificate s n ↔ 1 ≤ n := by
  constructor
  · exact fun h => h.1
  · exact periodicSheetExplicitGridCOVCertificate_of_one_le s

/-- Each fixed certificate layer is literally `univ` or `empty`; in
particular it is closed. -/
theorem isClosed_periodicSheetExplicitGridCOVCertificate_layer (n : ℕ) :
    IsClosed {s : ℝ | IsPeriodicSheetExplicitGridCOVCertificate s n} := by
  by_cases hn : 1 ≤ n
  · have hset : {s : ℝ | IsPeriodicSheetExplicitGridCOVCertificate s n} = univ := by
      ext s
      simp [periodicSheetExplicitGridCOVCertificate_iff, hn]
    rw [hset]
    exact isClosed_univ
  · have hset : {s : ℝ | IsPeriodicSheetExplicitGridCOVCertificate s n} = ∅ := by
      ext s
      simp [periodicSheetExplicitGridCOVCertificate_iff, hn]
    rw [hset]
    exact isClosed_empty

theorem measurableSet_periodicSheetExplicitGridCOVCertificate_layer (n : ℕ) :
    MeasurableSet {s : ℝ | IsPeriodicSheetExplicitGridCOVCertificate s n} :=
  (isClosed_periodicSheetExplicitGridCOVCertificate_layer n).measurableSet

/-- Least valid explicit grid index.  This selector is specific to the
displayed periodic-sheet affine chart. -/
noncomputable def periodicSheetExplicitGridCOVIndex (s : ℝ) : ℕ := by
  classical
  exact Nat.find ⟨1, periodicSheetExplicitGridCOVCertificate_of_one_le s le_rfl⟩

theorem periodicSheetExplicitGridCOVIndex_eq_one (s : ℝ) :
    periodicSheetExplicitGridCOVIndex s = 1 := by
  classical
  unfold periodicSheetExplicitGridCOVIndex
  apply (Nat.find_eq_iff _).mpr
  constructor
  · exact periodicSheetExplicitGridCOVCertificate_of_one_le s le_rfl
  · intro m hm hcertificate
    have hpositive := (periodicSheetExplicitGridCOVCertificate_iff s m).mp hcertificate
    omega

theorem measurable_periodicSheetExplicitGridCOVIndex :
    Measurable periodicSheetExplicitGridCOVIndex := by
  have hconst : periodicSheetExplicitGridCOVIndex = fun _ : ℝ => 1 := by
    funext s
    exact periodicSheetExplicitGridCOVIndex_eq_one s
  rw [hconst]
  exact measurable_const

end

end VPSP.P2NSRSPeriodicSheetExplicitGridCOV

#print axioms VPSP.P2NSRSPeriodicSheetExplicitGridCOV.periodicSheetGrid_ball_subset_tube
#print axioms VPSP.P2NSRSPeriodicSheetExplicitGridCOV.isClosed_periodicSheetExplicitGridCOVCertificate_layer
#print axioms VPSP.P2NSRSPeriodicSheetExplicitGridCOV.periodicSheetExplicitGridCOVIndex_eq_one
#print axioms VPSP.P2NSRSPeriodicSheetExplicitGridCOV.measurable_periodicSheetExplicitGridCOVIndex
