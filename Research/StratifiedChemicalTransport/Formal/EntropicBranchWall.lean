import Research.StratifiedChemicalTransport.Formal.FiniteBranchStability

/-!
# Entropic calibration of the finite branch wall

The two vertices classified in `FiniteBranchStability` are assigned their exact
relative costs `0` and `τ`.  At temperature `ε > 0`, the normalized Gibbs law
is the two-state logistic law.  This file proves its exact algebra, its
coordinate-free behaviour under relabelling, its fixed-gap exponential
suppression, the `τ = λ ε` boundary layer, and the impossibility of uniformly
continuing the hard selector through `τ = 0`.

These are finite entropic-LP calibration statements.  They are deliberately
not presented as a continuous stratified optimal-transport theorem.
-/

namespace Research.StratifiedChemicalTransport

noncomputable section

inductive StabilityBranch where
  | monge
  | split
  deriving DecidableEq, Fintype

def swapStabilityBranch : StabilityBranch → StabilityBranch
  | .monge => .split
  | .split => .monge

theorem swapStabilityBranch_involutive (b : StabilityBranch) :
    swapStabilityBranch (swapStabilityBranch b) = b := by
  cases b <;> rfl

/-- Relative to the Monge vertex, the split vertex has exact excess cost `τ`. -/
def branchExcessCost (τ : ℝ) : StabilityBranch → ℝ
  | .monge => 0
  | .split => τ

theorem branchExcessCost_matches_transport_gap (τ : ℝ) :
    branchExcessCost τ StabilityBranch.split =
      realPlanCost (stabilityCost τ) stabilitySplitPlan -
        realPlanCost (stabilityCost τ) stabilityMongePlan := by
  simp only [branchExcessCost]
  exact (stability_exact_cost_gap τ).symm

def branchGibbsNumerator (τ ε : ℝ) (b : StabilityBranch) : ℝ :=
  Real.exp (-(branchExcessCost τ b) / ε)

def branchGibbsNormalizer (τ ε : ℝ) : ℝ :=
  branchGibbsNumerator τ ε .monge + branchGibbsNumerator τ ε .split

def branchGibbsWeight (τ ε : ℝ) (b : StabilityBranch) : ℝ :=
  branchGibbsNumerator τ ε b / branchGibbsNormalizer τ ε

theorem branchGibbsNormalizer_pos (τ ε : ℝ) :
    0 < branchGibbsNormalizer τ ε := by
  unfold branchGibbsNormalizer
  exact add_pos (Real.exp_pos _) (Real.exp_pos _)

theorem branchGibbsWeight_pos (τ ε : ℝ) (_temperature : 0 < ε)
    (b : StabilityBranch) :
    0 < branchGibbsWeight τ ε b := by
  exact div_pos (Real.exp_pos _) (branchGibbsNormalizer_pos τ ε)

theorem branchGibbsWeight_monge_formula (τ ε : ℝ) :
    branchGibbsWeight τ ε .monge =
      1 / (1 + Real.exp (-τ / ε)) := by
  simp [branchGibbsWeight, branchGibbsNormalizer, branchGibbsNumerator,
    branchExcessCost]

theorem branchGibbsWeight_split_formula (τ ε : ℝ) :
    branchGibbsWeight τ ε .split =
      Real.exp (-τ / ε) / (1 + Real.exp (-τ / ε)) := by
  simp [branchGibbsWeight, branchGibbsNormalizer, branchGibbsNumerator,
    branchExcessCost]

theorem branchGibbsWeight_sum_one (τ ε : ℝ) :
    branchGibbsWeight τ ε .monge + branchGibbsWeight τ ε .split = 1 := by
  rw [branchGibbsWeight_monge_formula, branchGibbsWeight_split_formula]
  have hden : 1 + Real.exp (-τ / ε) ≠ 0 := by positivity
  field_simp

/-! ## Relabelling changes coordinates, not the unlabeled law -/

def relabeledBranchExcessCost (τ : ℝ) (b : StabilityBranch) : ℝ :=
  branchExcessCost τ (swapStabilityBranch b)

def relabeledBranchGibbsNumerator (τ ε : ℝ) (b : StabilityBranch) : ℝ :=
  Real.exp (-(relabeledBranchExcessCost τ b) / ε)

def relabeledBranchGibbsNormalizer (τ ε : ℝ) : ℝ :=
  relabeledBranchGibbsNumerator τ ε .monge +
    relabeledBranchGibbsNumerator τ ε .split

def relabeledBranchGibbsWeight (τ ε : ℝ) (b : StabilityBranch) : ℝ :=
  relabeledBranchGibbsNumerator τ ε b / relabeledBranchGibbsNormalizer τ ε

theorem relabeledBranchGibbsNormalizer_eq (τ ε : ℝ) :
    relabeledBranchGibbsNormalizer τ ε = branchGibbsNormalizer τ ε := by
  simp [relabeledBranchGibbsNormalizer, relabeledBranchGibbsNumerator,
    relabeledBranchExcessCost, branchGibbsNormalizer, branchGibbsNumerator,
    swapStabilityBranch]
  ring

theorem relabeledBranchGibbsWeight_eq (τ ε : ℝ) (b : StabilityBranch) :
    relabeledBranchGibbsWeight τ ε b =
      branchGibbsWeight τ ε (swapStabilityBranch b) := by
  unfold relabeledBranchGibbsWeight branchGibbsWeight
  rw [relabeledBranchGibbsNormalizer_eq]
  rfl

/-- Equality of expectations after simultaneously relabelling the weights and
the observable is the finite meaning of equality of the unlabeled laws. -/
theorem relabel_invariant_unlabeled_expectation (τ ε : ℝ)
    (observable : StabilityBranch → ℝ) :
    ∑ b, relabeledBranchGibbsWeight τ ε b *
        observable (swapStabilityBranch b) =
      ∑ b, branchGibbsWeight τ ε b * observable b := by
  have hUniv : (Finset.univ : Finset StabilityBranch) =
      {StabilityBranch.monge, StabilityBranch.split} := by decide
  simp [hUniv, relabeledBranchGibbsWeight_eq, swapStabilityBranch]
  ring

/-! ## Fixed-gap exponential suppression -/

theorem split_to_monge_weight_ratio (τ ε : ℝ) :
    branchGibbsWeight τ ε .split / branchGibbsWeight τ ε .monge =
      Real.exp (-τ / ε) := by
  rw [branchGibbsWeight_monge_formula, branchGibbsWeight_split_formula]
  have hden : 1 + Real.exp (-τ / ε) ≠ 0 := by positivity
  have hexp : Real.exp (-τ / ε) ≠ 0 := Real.exp_ne_zero _
  field_simp

theorem split_weight_exponentially_suppressed {τ ε : ℝ}
    (gap : 0 < τ) (temperature : 0 < ε) :
    branchGibbsWeight τ ε .split ≤ Real.exp (-τ / ε) ∧
      branchGibbsWeight τ ε .split /
        branchGibbsWeight τ ε .monge < 1 := by
  constructor
  · rw [branchGibbsWeight_split_formula]
    apply (div_le_iff₀ (by positivity : 0 < 1 + Real.exp (-τ / ε))).2
    have hexp := Real.exp_pos (-τ / ε)
    nlinarith
  · rw [split_to_monge_weight_ratio]
    rw [Real.exp_lt_one_iff]
    have hquotient : 0 < τ / ε := div_pos gap temperature
    have hneg : -τ / ε = -(τ / ε) := by ring
    rw [hneg]
    linarith

theorem monge_weight_alternate_formula (τ ε : ℝ) :
    branchGibbsWeight τ ε .monge =
      Real.exp (τ / ε) / (1 + Real.exp (τ / ε)) := by
  rw [branchGibbsWeight_monge_formula]
  have hneg : -τ / ε = -(τ / ε) := by ring
  rw [hneg, Real.exp_neg]
  have hexp : Real.exp (τ / ε) ≠ 0 := Real.exp_ne_zero _
  field_simp
  ring

theorem monge_to_split_weight_ratio (τ ε : ℝ) :
    branchGibbsWeight τ ε .monge / branchGibbsWeight τ ε .split =
      Real.exp (τ / ε) := by
  rw [monge_weight_alternate_formula, branchGibbsWeight_split_formula]
  have hneg : -τ / ε = -(τ / ε) := by ring
  rw [hneg, Real.exp_neg]
  have hpos : 0 < Real.exp (τ / ε) := Real.exp_pos _
  field_simp
  ring

theorem monge_weight_exponentially_suppressed {τ ε : ℝ}
    (gap : τ < 0) (temperature : 0 < ε) :
    branchGibbsWeight τ ε .monge ≤ Real.exp (τ / ε) ∧
      branchGibbsWeight τ ε .monge /
        branchGibbsWeight τ ε .split < 1 := by
  constructor
  · rw [monge_weight_alternate_formula]
    apply (div_le_iff₀ (by positivity : 0 < 1 + Real.exp (τ / ε))).2
    have hexp := Real.exp_pos (τ / ε)
    nlinarith
  · rw [monge_to_split_weight_ratio]
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos gap temperature

theorem exp_negative_fixed_gap_tendsto_zero {gap : ℝ} (positiveGap : 0 < gap) :
    Filter.Tendsto (fun ε : ℝ => Real.exp (-gap / ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hinv : Filter.Tendsto (fun ε : ℝ => ε⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    tendsto_inv_nhdsGT_zero
  have hmul : Filter.Tendsto (fun ε : ℝ => gap * ε⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    hinv.const_mul_atTop positiveGap
  have hneg : Filter.Tendsto (fun ε : ℝ => -(gap * ε⁻¹))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp hmul
  exact (Real.tendsto_exp_atBot.comp hneg).congr' (by
    filter_upwards [] with ε
    simp [div_eq_mul_inv])

/-- For a fixed positive objective gap, the suboptimal split mass vanishes as
temperature tends to zero from above. -/
theorem split_weight_fixed_gap_zero_temperature {τ : ℝ} (gap : 0 < τ) :
    Filter.Tendsto (fun ε : ℝ => branchGibbsWeight τ ε .split)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hexp := exp_negative_fixed_gap_tendsto_zero gap
  have hden : Filter.Tendsto (fun ε : ℝ => 1 + Real.exp (-τ / ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa only [add_zero] using hexp.const_add 1
  have hdiv := hexp.div hden (by norm_num : (1 : ℝ) ≠ 0)
  rw [show (fun ε : ℝ => branchGibbsWeight τ ε .split) =
      fun ε => Real.exp (-τ / ε) / (1 + Real.exp (-τ / ε)) by
        funext ε
        exact branchGibbsWeight_split_formula τ ε]
  convert hdiv using 1
  · funext ε
    rfl
  · norm_num

/-- For a fixed negative gap, the suboptimal Monge mass has the symmetric
zero-temperature limit. -/
theorem monge_weight_fixed_gap_zero_temperature {τ : ℝ} (gap : τ < 0) :
    Filter.Tendsto (fun ε : ℝ => branchGibbsWeight τ ε .monge)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hexpBase := exp_negative_fixed_gap_tendsto_zero (neg_pos.mpr gap)
  have hexp : Filter.Tendsto (fun ε : ℝ => Real.exp (τ / ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    hexpBase.congr' (by
      filter_upwards [] with ε
      congr 1
      ring)
  have hden : Filter.Tendsto (fun ε : ℝ => 1 + Real.exp (τ / ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa only [add_zero] using hexp.const_add 1
  have hdiv := hexp.div hden (by norm_num : (1 : ℝ) ≠ 0)
  rw [show (fun ε : ℝ => branchGibbsWeight τ ε .monge) =
      fun ε => Real.exp (τ / ε) / (1 + Real.exp (τ / ε)) by
        funext ε
        exact monge_weight_alternate_formula τ ε]
  convert hdiv using 1
  · funext ε
    rfl
  · norm_num

/-! ## Wall law and exact logistic boundary layer -/

theorem zero_gap_gibbs_balanced (ε : ℝ) (_temperature : 0 < ε) :
    branchGibbsWeight 0 ε .monge = 1 / 2 ∧
      branchGibbsWeight 0 ε .split = 1 / 2 := by
  constructor <;> simp [branchGibbsWeight_monge_formula,
    branchGibbsWeight_split_formula] <;> norm_num

theorem logistic_boundary_layer_monge (scale ε : ℝ) (temperature : 0 < ε) :
    branchGibbsWeight (scale * ε) ε .monge =
      1 / (1 + Real.exp (-scale)) := by
  rw [branchGibbsWeight_monge_formula]
  congr 3
  field_simp

theorem logistic_boundary_layer_split (scale ε : ℝ) (temperature : 0 < ε) :
    branchGibbsWeight (scale * ε) ε .split =
      Real.exp (-scale) / (1 + Real.exp (-scale)) := by
  rw [branchGibbsWeight_split_formula]
  have hscale : -(scale * ε) / ε = -scale := by
    field_simp
  rw [hscale]

/-! ## The hard selector cannot be uniformly continued through the wall -/

def hardMongeIndicator (τ : ℝ) : ℝ :=
  if 0 ≤ τ then 1 else 0

theorem hardMongeIndicator_not_uniformContinuous :
    ¬ UniformContinuous hardMongeIndicator := by
  intro continuous
  rw [Metric.uniformContinuous_iff] at continuous
  obtain ⟨δ, positiveδ, control⟩ := continuous (1 / 2) (by norm_num)
  have close : dist (δ / 4) (-(δ / 4)) < δ := by
    rw [Real.dist_eq]
    rw [show δ / 4 - -(δ / 4) = δ / 2 by ring]
    rw [abs_of_pos (by linarith)]
    linarith
  have imageClose := control close
  rw [Real.dist_eq] at imageClose
  simp [hardMongeIndicator, le_of_lt (by linarith : 0 < δ / 4),
    not_le.mpr (by linarith : -(δ / 4) < 0)] at imageClose
  norm_num at imageClose

end

end Research.StratifiedChemicalTransport
