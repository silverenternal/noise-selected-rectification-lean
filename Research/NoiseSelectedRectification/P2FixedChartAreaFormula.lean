import Research.NoiseSelectedRectification.P2TopologicalMeasureComparison
import Research.NoiseSelectedRectification.P2ContinuousJacobianComparison
import Research.NoiseSelectedRectification.P2N1ImagePullbackMeasure
import Research.NoiseSelectedRectification.P2NSRSAreaSqueezeNeighborhood
import Mathlib.MeasureTheory.Measure.WithDensity

namespace VPSP.P2FixedChartAreaFormula
open MeasureTheory Set Filter Topology
open scoped ENNReal
open VPSP.P2TopologicalMeasureComparison
open VPSP.P2ContinuousJacobianComparison VPSP.P2N1ImagePullbackMeasure
noncomputable section

theorem area_upperFactor_tendsto_one (k : ℕ) :
    Tendsto (fun δ : ℝ =>
      (Real.toNNReal (1 + δ) : ℝ≥0∞) ^ (k : ℝ) * (ENNReal.ofReal (1 - δ))⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hp : Tendsto (fun δ : ℝ => ENNReal.ofReal (1 + δ))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h : Continuous (fun δ : ℝ => ENNReal.ofReal (1 + δ)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.add continuous_id)
    simpa using (h.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hm : Tendsto (fun δ : ℝ => ENNReal.ofReal (1 - δ))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h : Continuous (fun δ : ℝ => ENNReal.ofReal (1 - δ)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id)
    simpa using (h.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  simpa only [ENNReal.rpow_natCast, ENNReal.ofReal, Function.comp_apply, one_pow, inv_one, one_mul] using
    ENNReal.Tendsto.mul (ENNReal.Tendsto.pow (n := k) hp) (Or.inl (by simp))
      (continuous_inv.tendsto (1 : ℝ≥0∞) |>.comp hm) (Or.inl (by simp))

theorem area_lowerFactor_tendsto_one (k : ℕ) :
    Tendsto (fun δ : ℝ =>
      ENNReal.ofReal (1 + δ) * (Real.toNNReal (1 - δ)⁻¹ : ℝ≥0∞) ^ (k : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hp : Tendsto (fun δ : ℝ => ENNReal.ofReal (1 + δ))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h : Continuous (fun δ : ℝ => ENNReal.ofReal (1 + δ)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.add continuous_id)
    simpa using (h.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hm : Tendsto (fun δ : ℝ => (1 - δ)⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    simpa using (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds) :
      Tendsto (fun δ : ℝ => 1 - δ) (𝓝[>] (0 : ℝ)) (𝓝 (1 - 0))).inv₀ (by norm_num)
  have hi := (ENNReal.continuous_ofReal.tendsto (1 : ℝ)).comp hm
  simpa only [ENNReal.rpow_natCast, ENNReal.ofReal_one, ENNReal.ofReal, Real.toNNReal_one, ENNReal.coe_one, Function.comp_apply, one_pow, one_mul] using
    ENNReal.Tendsto.mul hp (Or.inl (by simp)) (ENNReal.Tendsto.pow (n := k) hi) (Or.inl (by simp))

/-- Injective immersion area formula with all local measure comparisons
derived from the actual derivative and Jacobian continuity. -/
theorem hausdorff_image_eq_integral_normDet_of_strict_immersion
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    {f : E → F} {S : Set E} (hS : MeasurableSet S)
    (hfc : ContinuousOn f S) (hfi : InjOn f S)
    (hderiv : ∀ x ∈ S, HasStrictFDerivAt f (fderiv ℝ f x) x)
    (hinj : ∀ x ∈ S, Function.Injective (fderiv ℝ f x))
    (hJ : ∀ x ∈ S, ContinuousAt (fun u => (fderiv ℝ f u).toLinearMap.normDet) x) :
    μHE[Module.finrank ℝ E] (f '' S) =
      ∫⁻ u in S, ENNReal.ofReal (fderiv ℝ f u).toLinearMap.normDet
        ∂(Measure.euclideanHausdorffMeasure (Module.finrank ℝ E)) := by
  let μ : Measure E := ambientImageMeasure f S (μHE[Module.finrank ℝ E])
  let ν : Measure E := (μHE[Module.finrank ℝ E]).withDensity
    (fun u => ENNReal.ofReal (fderiv ℝ f u).toLinearMap.normDet)
  have heval : ∀ B : Set E, MeasurableSet B → B ⊆ S → μ B =
      μHE[Module.finrank ℝ E] (f '' B) := fun _ hB hBS =>
    ambientImageMeasure_apply hS hfc hfi _ hB hBS
  have hνeval : ∀ B : Set E, MeasurableSet B → ν B =
      ∫⁻ u in B, ENNReal.ofReal (fderiv ℝ f u).toLinearMap.normDet
        ∂(Measure.euclideanHausdorffMeasure (Module.finrank ℝ E)) := fun _ hB =>
    withDensity_apply _ hB
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < 1 :=
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)
  have hlocal : ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ x ∈ S,
      ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
        ∀ B : Set E, MeasurableSet B → B ⊆ S ∩ U →
          μ B ≤ ((Real.toNNReal (1 + δ) : ℝ≥0∞) ^ (Module.finrank ℝ E : ℝ) *
            (ENNReal.ofReal (1 - δ))⁻¹) * ν B ∧
          ν B ≤ (ENNReal.ofReal (1 + δ) *
            (Real.toNNReal (1 - δ)⁻¹ : ℝ≥0∞) ^ (Module.finrank ℝ E : ℝ)) * μ B := by
    intro δ hδ hδ1 x hx
    obtain ⟨r, hr, hbounds⟩ := exists_closedBall_image_integral_comparison
      (hderiv x hx) (hinj x hx) (hJ x hx) hδ hδ1
    refine ⟨Metric.ball x r, Metric.isOpen_ball, Metric.mem_ball_self hr, ?_⟩
    intro B hB hBS
    rw [heval B hB (hBS.trans inter_subset_left), hνeval B hB]
    exact hbounds B (hBS.trans (inter_subset_right.trans Metric.ball_subset_closedBall)) hB
  have heq : μ S = ν S := measure_eq_of_local_comparison_tendsto_one hS
    (area_upperFactor_tendsto_one (Module.finrank ℝ E))
    (area_lowerFactor_tendsto_one (Module.finrank ℝ E))
    (hsmall.mono fun δ hδ x hx => by
      obtain ⟨U, ho, hxU, hb⟩ := hlocal δ hδ.1 hδ.2 x hx
      exact ⟨U, ho, hxU, fun B hB hBS => (hb B hB hBS).1⟩)
    (hsmall.mono fun δ hδ x hx => by
      obtain ⟨U, ho, hxU, hb⟩ := hlocal δ hδ.1 hδ.2 x hx
      exact ⟨U, ho, hxU, fun B hB hBS => (hb B hB hBS).2⟩)
  simpa only [heval S hS Subset.rfl, hνeval S hS] using heq

open VPSP.P1CleanStratumLocalGeometry VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSCleanStratumCompatibility VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSFixedLevelSlice VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSAreaSqueezeNeighborhood

/-- A single positive owned inverse-slice neighbourhood satisfies the exact
nonlinear area identity on every Borel subcell. -/
theorem exists_owned_inverseTangentSlice_area_formula
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    [MeasurableSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)]
    [BorelSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)]
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d) :
    let base := (rankSelectedOrthogonalProductChart data.forward
      (hclean.1.of_le (by norm_num)) x x).2
    let n := Module.finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
    ∃ r > 0, ∀ cell ⊆ Metric.closedBall base r, MeasurableSet cell →
      (∀ u ∈ cell, inverseTangentSlice data hclean x u ∈ data.stratum alpha) ∧
      μHE[n] (inverseTangentSlice data hclean x '' cell) =
        ∫⁻ u in cell, ENNReal.ofReal (inverseTangentSliceMetricJacobian data hclean x u)
          ∂(Measure.euclideanHausdorffMeasure n) := by
  dsimp only
  let base := (rankSelectedOrthogonalProductChart data.forward
    (hclean.1.of_le (by norm_num)) x x).2
  obtain ⟨r₀, hr₀, _, _, _, hinj, hwindow, hcont, _⟩ :=
    exists_posRadius_owned_areaSqueeze_neighborhood data hclean howner alpha hx
      target_to_ambient (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨r₁, hr₁, hc1⟩ := exists_owned_c1_inverseTangentSlice_ball
    data hclean howner alpha hx target_to_ambient
  have hmin : 0 < min r₀ r₁ := lt_min hr₀ hr₁
  have hsub₀ : Metric.closedBall base (min r₀ r₁ / 2) ⊆ Metric.ball base r₀ :=
    Metric.closedBall_subset_ball ((half_lt_self hmin).trans_le (min_le_left _ _))
  have hsub₁ : Metric.closedBall base (min r₀ r₁ / 2) ⊆ Metric.ball base r₁ :=
    Metric.closedBall_subset_ball ((half_lt_self hmin).trans_le (min_le_right _ _))
  refine ⟨min r₀ r₁ / 2, half_pos hmin, ?_⟩
  intro cell hcell hmeas
  have hcell₀ : cell ⊆ Metric.closedBall base r₀ :=
    hcell.trans (hsub₀.trans Metric.ball_subset_closedBall)
  have hstrict : ∀ u ∈ cell,
      HasStrictFDerivAt (inverseTangentSlice data hclean x)
        (fderiv ℝ (inverseTangentSlice data hclean x) u) u := by
    intro u hu
    exact ((hc1 u (hsub₁ (hcell hu))).2).hasStrictFDerivAt (by norm_num)
  refine ⟨fun u hu => (hwindow u (hcell₀ hu)).1, ?_⟩
  apply hausdorff_image_eq_integral_normDet_of_strict_immersion hmeas
    (fun u hu => (hstrict u hu).hasFDerivAt.continuousAt.continuousWithinAt)
    (hinj.mono hcell₀) hstrict
  · intro u hu
    exact (((fderiv ℝ (inverseTangentSlice data hclean x) u).toLinearMap.normDet_ne_zero_tfae).out
      0 4).mp (ne_of_gt (hwindow u (hcell₀ hu)).2.1)
  · intro u hu
    exact hcont.continuousAt (Filter.mem_of_superset
      (Metric.isOpen_ball.mem_nhds (hsub₀ (hcell hu))) Metric.ball_subset_closedBall)

/-- A fixed normal-coordinate slice exposes exactly the hypotheses consumed by
the injective Euclidean area formula, together with its resulting identity.
All clauses concern one and the same compact Borel subcell of the actual
inverse chart.  This is a fixed-slice interface only: it contains neither a
coarea assertion nor a statement about a global Hausdorff measure. -/
theorem exists_owned_inverseTangentSlice_injective_area_interface
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    [MeasurableSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)]
    [BorelSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)]
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d) :
    let base := (rankSelectedOrthogonalProductChart data.forward
      (hclean.1.of_le (by norm_num)) x x).2
    let n := Module.finrank ℝ (fderiv ℝ
      (derivativeRangeResidual data.forward x) x).toLinearMap.ker
    ∃ r > 0, ∀ cell ⊆ Metric.closedBall base r, MeasurableSet cell →
      ContinuousOn (inverseTangentSlice data hclean x) cell ∧
      Set.InjOn (inverseTangentSlice data hclean x) cell ∧
      (∀ u ∈ cell, HasStrictFDerivAt (inverseTangentSlice data hclean x)
        (fderiv ℝ (inverseTangentSlice data hclean x) u) u) ∧
      (∀ u ∈ cell, Function.Injective
        (fderiv ℝ (inverseTangentSlice data hclean x) u)) ∧
      (∀ u ∈ cell, inverseTangentSlice data hclean x u ∈ data.stratum alpha) ∧
      Measure.euclideanHausdorffMeasure n (inverseTangentSlice data hclean x '' cell) =
        ∫⁻ u in cell, ENNReal.ofReal
          (inverseTangentSliceMetricJacobian data hclean x u)
          ∂(Measure.euclideanHausdorffMeasure n) := by
  dsimp only
  let base := (rankSelectedOrthogonalProductChart data.forward
    (hclean.1.of_le (by norm_num)) x x).2
  obtain ⟨rA, hrA, hA⟩ := exists_owned_inverseTangentSlice_area_formula
    data hclean howner alpha hx target_to_ambient
  obtain ⟨rS, hrS, _, _, _, hinjS, hownedS, _, _⟩ :=
    exists_posRadius_owned_areaSqueeze_neighborhood data hclean howner alpha hx
      target_to_ambient (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨rC, hrC, hc1⟩ := exists_owned_c1_inverseTangentSlice_ball
    data hclean howner alpha hx target_to_ambient
  let r := min rA (min rS rC) / 2
  have hr : 0 < r := half_pos (lt_min hrA (lt_min hrS hrC))
  have hsubA : Metric.closedBall base r ⊆ Metric.closedBall base rA :=
    Metric.closedBall_subset_closedBall
      ((half_le_self (lt_min hrA (lt_min hrS hrC)).le).trans (min_le_left _ _))
  have hsubS : Metric.closedBall base r ⊆ Metric.closedBall base rS :=
    Metric.closedBall_subset_closedBall
      ((half_le_self (lt_min hrA (lt_min hrS hrC)).le).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
  have hsubC : Metric.closedBall base r ⊆ Metric.ball base rC :=
    Metric.closedBall_subset_ball
      ((half_lt_self (lt_min hrA (lt_min hrS hrC))).trans_le
        ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨r, hr, ?_⟩
  intro cell hcell hmeas
  have hstrict : ∀ u ∈ cell,
      HasStrictFDerivAt (inverseTangentSlice data hclean x)
        (fderiv ℝ (inverseTangentSlice data hclean x) u) u := by
    intro u hu
    exact (hc1 u (hsubC (hcell hu))).2.hasStrictFDerivAt (by norm_num)
  refine ⟨fun u hu => (hstrict u hu).hasFDerivAt.continuousAt.continuousWithinAt,
    hinjS.mono (hcell.trans hsubS), hstrict, ?_,
    fun u hu => (hownedS u (hsubS (hcell hu))).1,
    (hA cell (hcell.trans hsubA) hmeas).2⟩
  intro u hu
  exact (((fderiv ℝ (inverseTangentSlice data hclean x) u).toLinearMap.normDet_ne_zero_tfae).out
    0 4).mp (ne_of_gt (hownedS u (hsubS (hcell hu))).2.1)

/-- Final fixed-domain assembly interface. The two local comparisons are
required on the same measurable space; this theorem performs only the exact
countable-cover and distortion-limit step, leaving construction of those
comparisons to the chart modules. -/
theorem fixed_domain_area_formula_of_local_factors
    {X A : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {μ ν : Measure X} {S : Set X}
    (hS : MeasurableSet S) {l : Filter A} [NeBot l]
    {c d : A → ℝ≥0∞} (hc : Tendsto c l (𝓝 1)) (hd : Tendsto d l (𝓝 1))
    (hμ : ∀ᶠ a in l, ∀ x ∈ S, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ B : Set X, MeasurableSet B → B ⊆ S ∩ U → μ B ≤ c a * ν B)
    (hν : ∀ᶠ a in l, ∀ x ∈ S, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ B : Set X, MeasurableSet B → B ⊆ S ∩ U → ν B ≤ d a * μ B) :
    μ S = ν S := by
  exact measure_eq_of_local_comparison_tendsto_one hS hc hd hμ hν

/-- A measurable embedding identifies the pullback image measure on every
Borel cell. This is the rewrite needed before applying the preceding assembly
interface to a chart's literal image measure. -/
theorem pullback_image_eval
    {E Y : Type*} [MeasurableSpace E] [MeasurableSpace Y]
    {f : E → Y} (hf : MeasurableEmbedding f) (H : Measure Y)
    {B : Set E} (hB : MeasurableSet B) :
    Measure.comap f H B = H (f '' B) := by
  exact Measure.comap_apply f hf.injective hf.measurableSet_image' H hB

end
end VPSP.P2FixedChartAreaFormula
#print axioms VPSP.P2FixedChartAreaFormula.fixed_domain_area_formula_of_local_factors
#print axioms VPSP.P2FixedChartAreaFormula.pullback_image_eval
#print axioms VPSP.P2FixedChartAreaFormula.hausdorff_image_eq_integral_normDet_of_strict_immersion
#print axioms VPSP.P2FixedChartAreaFormula.exists_owned_inverseTangentSlice_area_formula
#print axioms VPSP.P2FixedChartAreaFormula.exists_owned_inverseTangentSlice_injective_area_interface
