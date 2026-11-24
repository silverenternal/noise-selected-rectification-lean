import Research.NoiseSelectedRectification.N2GenericCommonFrameIncidenceCharge20260927

/-! A minimal curved-chart Jacobian/overlap interface: domination of the
actual prior pushforward transfers a one-time common-frame incidence charge
back to the same physical preimage. No `G_q`/likelihood identification. -/

namespace VPSP.N2CurvedChartOwnerIncidenceTransfer20260927

open Set MeasureTheory
open scoped ENNReal
open VPSP.N2GenericCommonFrameIncidenceCharge20260927
open VPSP.P2NSRSCountableOwnershipCover

noncomputable section

/-- The measurable preimage of a chart region has at most the product-frame
mass multiplied by a verified Jacobian/multiplicity ceiling. -/
theorem chart_preimage_measureReal_le_product
    {Ω A T : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSpace T]
    (mu : Measure Ω) (normal : Measure A) (tangent : Measure T)
    [IsFiniteMeasure normal] [IsFiniteMeasure tangent]
    (chart : Ω → A × T) (hchart : Measurable chart)
    (M : ℝ) (hM : 0 ≤ M)
    (hdom : Measure.map chart mu ≤
      ENNReal.ofReal M • (normal.prod tangent))
    (S : Set (A × T)) (hS : MeasurableSet S) :
    mu.real (chart ⁻¹' S) ≤ M * (normal.prod tangent).real S := by
  have hmass : mu (chart ⁻¹' S) ≤
      ENNReal.ofReal M * (normal.prod tangent) S := by
    rw [← Measure.map_apply hchart hS]
    simpa only [Measure.smul_apply, smul_eq_mul] using hdom S
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (normal.prod tangent) S))
    hmass
  simpa only [Measure.real, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hM] using hreal

variable {A T : Type*} [MetricSpace A] [MeasurableSpace A]
  [MetricSpace T] [MeasurableSpace T]

/-- The chart incidence union is measurable when the open product-frame
sources are measurable; no regularity of the zero trace sets is needed
because metric thickenings are open. -/
theorem measurableSet_commonFrameIncidenceTube
    [OpensMeasurableSpace (A × T)]
    (U : ℕ → Set (A × T)) (hU : ∀ n, MeasurableSet (U n))
    (Z : ℕ → Set (A × T)) (N : ℕ) (radius : ℝ) :
    MeasurableSet (commonFrameIncidenceTube U Z N radius) := by
  unfold commonFrameIncidenceTube
  exact MeasurableSet.iUnion (fun n => MeasurableSet.iUnion (fun _ =>
    (measurableSet_disjointifyCover U hU n).inter
      (Metric.isOpen_thickening.measurableSet)))

/-- A curved physical chart inherits the one-time rank-`q` incidence charge
when its actual prior pushforward obeys a proved Jacobian/multiplicity
domination. The preimage is literal; no alternative cells are introduced. -/
theorem exists_initial_curvedChart_incidencePreimage_small_power_charge
    {Ω : Type*} [MeasurableSpace Ω]
    [OpensMeasurableSpace (A × T)]
    (mu : Measure Ω)
    (chart : Ω → A × T) (hchart : Measurable chart)
    (U : ℕ → Set (A × T)) (hopen : ∀ n, IsOpen (U n))
    (Z : ℕ → Set (A × T)) (a0 : A)
    (hzero : ∀ n p, p ∈ Z n → p.1 = a0)
    (hcover : ∀ s : T, (a0, s) ∈ ⋃ n, U n)
    (normal : Measure A) (tangent : Measure T)
    [IsFiniteMeasure normal] [IsFiniteMeasure tangent]
    (q : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (hnormal : ∀ radius : ℝ, 0 < radius →
      normal (Metric.ball a0 radius) ≤ ENNReal.ofReal (D * radius ^ q))
    (htight : ∀ theta : ℝ, 0 < theta →
      ∃ K : Set T, IsCompact K ∧ tangent.real Kᶜ ≤ theta)
    (M : ℝ) (hM : 0 ≤ M)
    (hdom : Measure.map chart mu ≤
      ENNReal.ofReal M • (normal.prod tangent))
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∃ delta : ℝ, 0 < delta ∧
      ∀ radius : ℝ, 0 < radius → radius < delta →
        mu.real (chart ⁻¹' commonFrameIncidenceTube U Z N radius) ≤
          eta * radius ^ q := by
  let theta := eta / (M + 1)
  have hden : 0 < M + 1 := by linarith
  have htheta : 0 < theta := div_pos heta hden
  obtain ⟨N, delta, hdelta, hcharge⟩ :=
    exists_initial_commonFrameIncidenceTube_small_power_charge
      U hopen Z a0 hzero hcover normal tangent q D hD hnormal
      htight htheta
  refine ⟨N, delta, hdelta, ?_⟩
  intro radius hradius hrdelta
  have htransfer := chart_preimage_measureReal_le_product
    mu normal tangent chart hchart M hM hdom
    (commonFrameIncidenceTube U Z N radius)
    (measurableSet_commonFrameIncidenceTube U
      (fun n => (hopen n).measurableSet) Z N radius)
  have hmult : M * (normal.prod tangent).real
      (commonFrameIncidenceTube U Z N radius) ≤
      M * (theta * radius ^ q) :=
    mul_le_mul_of_nonneg_left (hcharge radius hradius hrdelta) hM
  have hcoef : M * theta ≤ eta := by
    have hle : M ≤ M + 1 := by linarith
    calc
      M * theta ≤ (M + 1) * theta :=
        mul_le_mul_of_nonneg_right hle htheta.le
      _ = eta := by
        dsimp [theta]
        field_simp [ne_of_gt hden]
  calc
    mu.real (chart ⁻¹' commonFrameIncidenceTube U Z N radius) ≤
        M * (normal.prod tangent).real
          (commonFrameIncidenceTube U Z N radius) := htransfer
    _ ≤ M * (theta * radius ^ q) := hmult
    _ = (M * theta) * radius ^ q := by ring
    _ ≤ eta * radius ^ q :=
      mul_le_mul_of_nonneg_right hcoef (pow_nonneg hradius.le _)

end
end VPSP.N2CurvedChartOwnerIncidenceTransfer20260927

#print axioms VPSP.N2CurvedChartOwnerIncidenceTransfer20260927.chart_preimage_measureReal_le_product
#print axioms VPSP.N2CurvedChartOwnerIncidenceTransfer20260927.measurableSet_commonFrameIncidenceTube
#print axioms VPSP.N2CurvedChartOwnerIncidenceTransfer20260927.exists_initial_curvedChart_incidencePreimage_small_power_charge
