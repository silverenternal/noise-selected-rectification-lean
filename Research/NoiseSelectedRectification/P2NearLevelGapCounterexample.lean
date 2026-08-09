import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Order.Field

/-!
# A P2 near-level-set obstruction

This is a distinct global obstruction from the countable-root escape witness.
The scalar residual below has one literal smooth zero fibre, yet possesses
points at a fixed vertical displacement whose residual tends to zero. It
therefore rules out deriving a positive exterior residual gap from the bare
zero-fibre identity and pointwise smoothness.

The module also computes the literal normal derivative on that sheet.  Thus
the obstruction survives uniform rank-one normal regularity and isolates the
separate global near-level-nonescape requirement in P2-G0.
-/

namespace VPSP.P2NearLevelGapCounterexample

open Filter Topology Set

noncomputable section

/-- The residual factor is strictly positive, but it approaches zero at the
fixed height y = 1 as x escapes. -/
def gapOnlyFactor (p : ℝ × ℝ) : ℝ :=
  1 - (1 - Real.exp (-(p.1 ^ 2))) * Real.exp (-((p.2 - 1) ^ 2))

/-- A smooth scalar residual with the single literal zero fibre y = 0. -/
def gapOnlyForward (p : ℝ × ℝ) : ℝ :=
  p.2 * gapOnlyFactor p

/-- The zero fibre is named explicitly so that the obstruction concerns the
physical complement, not an unspecified chart complement. -/
def gapOnlyZeroFibre : Set (ℝ × ℝ) := {p | p.2 = 0}

/-- A fixed physical tube about the zero fibre. -/
def gapOnlyHalfNormalStrip : Set (ℝ × ℝ) := {p | |p.2| < (1 / 2 : ℝ)}

/-- A literal fixed-width normal strip about the sole sheet.  The parameter is
kept explicit because the obstruction is not tied to one convenient radius. -/
def gapOnlyNormalStrip (rho : ℝ) : Set (ℝ × ℝ) := {p | |p.2| < rho}

/-- The sequence remains a unit vertical distance from the zero fibre. -/
def gapOnlyEscapingSequence (n : ℕ) : ℝ × ℝ := ((n : ℝ), 1)

theorem gapOnlyFactor_pos (p : ℝ × ℝ) : 0 < gapOnlyFactor p := by
  unfold gapOnlyFactor
  have hxexp_le_one : Real.exp (-(p.1 ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  have hx : 0 ≤ 1 - Real.exp (-(p.1 ^ 2)) :=
    sub_nonneg.mpr hxexp_le_one
  have hx_lt_one : 1 - Real.exp (-(p.1 ^ 2)) < 1 :=
    sub_lt_self _ (Real.exp_pos _)
  have hyexp_le_one : Real.exp (-((p.2 - 1) ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  have hproduct_lt_one :
      (1 - Real.exp (-(p.1 ^ 2))) * Real.exp (-((p.2 - 1) ^ 2)) < 1 := by
    calc
      (1 - Real.exp (-(p.1 ^ 2))) * Real.exp (-((p.2 - 1) ^ 2)) ≤
          (1 - Real.exp (-(p.1 ^ 2))) * 1 :=
        mul_le_mul_of_nonneg_left hyexp_le_one hx
      _ = 1 - Real.exp (-(p.1 ^ 2)) := mul_one _
      _ < 1 := hx_lt_one
  exact sub_pos.mpr hproduct_lt_one

/-- The factor on the zero fibre has a uniform positive lower bound.  Thus
the exterior-gap failure below is not caused by a flattening normal derivative
at infinity. -/
theorem gapOnlyFactor_on_zeroFibre_lower (a : ℝ) :
    1 - Real.exp (-1 : ℝ) ≤ gapOnlyFactor (a, 0) := by
  have hleft_nonneg : 0 ≤ 1 - Real.exp (-(a ^ 2)) := by
    apply sub_nonneg.mpr
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  have hleft_le_one : 1 - Real.exp (-(a ^ 2)) ≤ 1 := by
    exact sub_le_self _ (Real.exp_nonneg _)
  have hright_nonneg : 0 ≤ Real.exp (-1 : ℝ) := Real.exp_nonneg _
  have hproduct :
      (1 - Real.exp (-(a ^ 2))) * Real.exp (-1 : ℝ) ≤ Real.exp (-1 : ℝ) := by
    calc
      (1 - Real.exp (-(a ^ 2))) * Real.exp (-1 : ℝ) ≤
          1 * Real.exp (-1 : ℝ) :=
        mul_le_mul_of_nonneg_right hleft_le_one hright_nonneg
      _ = Real.exp (-1 : ℝ) := one_mul _
  have hsub := sub_le_sub_left hproduct 1
  simpa [gapOnlyFactor] using hsub

theorem one_sub_exp_neg_one_pos : 0 < 1 - Real.exp (-1 : ℝ) := by
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))

theorem differentiableAt_gapOnlyFactor (p : ℝ × ℝ) :
    DifferentiableAt ℝ gapOnlyFactor p := by
  unfold gapOnlyFactor
  fun_prop

/-- The normal derivative of the new obstruction is uniformly nonzero along
its only zero fibre. -/
theorem hasFDerivAt_gapOnlyForward_on_zeroFibre (a : ℝ) :
    HasFDerivAt gapOnlyForward
      (gapOnlyFactor (a, 0) • ContinuousLinearMap.snd ℝ ℝ ℝ) (a, 0) := by
  let z : ℝ × ℝ := (a, 0)
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd
  have hfactor : HasFDerivAt gapOnlyFactor (fderiv ℝ gapOnlyFactor z) z :=
    (differentiableAt_gapOnlyFactor z).hasFDerivAt
  have hproduct := hsnd.mul hfactor
  unfold gapOnlyForward
  change HasFDerivAt (fun p : ℝ × ℝ => p.2 * gapOnlyFactor p)
    (gapOnlyFactor (a, 0) • ContinuousLinearMap.snd ℝ ℝ ℝ) (a, 0)
  convert hproduct using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro w
  simp [z]

theorem fderiv_gapOnlyForward_on_zeroFibre (a : ℝ) :
    fderiv ℝ gapOnlyForward (a, 0) =
      gapOnlyFactor (a, 0) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
  (hasFDerivAt_gapOnlyForward_on_zeroFibre a).fderiv

/-- Every point of the sole zero fibre is regular, with a normal scale bounded
below independently of its base coordinate. -/
theorem fderiv_gapOnlyForward_on_zeroFibre_surjective (a : ℝ) :
    Function.Surjective (fderiv ℝ gapOnlyForward (a, 0)) := by
  rw [fderiv_gapOnlyForward_on_zeroFibre]
  intro b
  let c : ℝ := gapOnlyFactor (a, 0)
  refine ⟨(0, b / c), ?_⟩
  change c * (b / c) = b
  exact mul_div_cancel₀ b (ne_of_gt (gapOnlyFactor_pos (a, 0)))

/-- Despite the nonproper near-level geometry, the exact zero fibre has no
hidden branch: positivity of the residual factor forces y = 0. -/
theorem gapOnlyForward_eq_zero_iff_mem_gapOnlyZeroFibre (p : ℝ × ℝ) :
    gapOnlyForward p = 0 ↔ p ∈ gapOnlyZeroFibre := by
  change p.2 * gapOnlyFactor p = 0 ↔ p.2 = 0
  constructor
  · intro h
    rcases mul_eq_zero.mp h with hy | hfactor
    · exact hy
    · exact False.elim ((ne_of_gt (gapOnlyFactor_pos p)) hfactor)
  · intro hy
    simp [hy]

/-- The real residual on the fixed-height escaping sequence is exactly a
Gaussian tail. -/
theorem gapOnlyForward_escapingSequence (n : ℕ) :
    gapOnlyForward (gapOnlyEscapingSequence n) = Real.exp (-((n : ℝ) ^ 2)) := by
  unfold gapOnlyForward gapOnlyFactor gapOnlyEscapingSequence
  simp

theorem tendsto_gapOnlyForward_escapingSequence_zero :
    Tendsto (fun n : ℕ => gapOnlyForward (gapOnlyEscapingSequence n)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun x : ℝ => -(x ^ 2)) atTop atBot := by
    exact tendsto_neg_atTop_atBot.comp
      (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
  have harg : Tendsto (fun n : ℕ => -((n : ℝ) ^ 2)) atTop atBot :=
    hsq.comp tendsto_natCast_atTop_atTop
  simpa [gapOnlyForward_escapingSequence, Function.comp_def] using
    Real.tendsto_exp_atBot.comp harg

theorem gapOnlyEscapingSequence_not_mem_gapOnlyHalfNormalStrip (n : ℕ) :
    gapOnlyEscapingSequence n ∉ gapOnlyHalfNormalStrip := by
  norm_num [gapOnlyEscapingSequence, gapOnlyHalfNormalStrip]

/-- The same escaped near-level channel lies outside every fixed normal strip
of width at most one, not merely the displayed half-width calibration. -/
theorem gapOnlyEscapingSequence_not_mem_gapOnlyNormalStrip
    {rho : ℝ} (hrho : rho ≤ 1) (n : ℕ) :
    gapOnlyEscapingSequence n ∉ gapOnlyNormalStrip rho := by
  intro hin
  have hlt : (1 : ℝ) < rho := by
    simpa [gapOnlyEscapingSequence, gapOnlyNormalStrip] using hin
  exact (not_lt_of_ge hrho) hlt

/-- Arbitrarily small genuine residuals occur outside one fixed physical tube. -/
theorem exists_gapOnly_near_level_outside_halfNormalStrip {eta : ℝ} (heta : 0 < eta) :
    ∃ n : ℕ, gapOnlyEscapingSequence n ∉ gapOnlyHalfNormalStrip ∧
      |gapOnlyForward (gapOnlyEscapingSequence n)| < eta := by
  have hevent : ∀ᶠ n : ℕ in atTop,
      dist (gapOnlyForward (gapOnlyEscapingSequence n)) 0 < eta :=
    Metric.tendsto_nhds.mp tendsto_gapOnlyForward_escapingSequence_zero eta heta
  obtain ⟨n, hn⟩ := eventually_atTop.1 hevent
  refine ⟨n, gapOnlyEscapingSequence_not_mem_gapOnlyHalfNormalStrip n, ?_⟩
  simpa [Real.dist_eq] using hn n le_rfl

/-- Every fixed normal strip of width at most one misses arbitrarily small
literal residuals. -/
theorem exists_gapOnly_near_level_outside_normalStrip
    {rho eta : ℝ} (hrho : rho ≤ 1) (heta : 0 < eta) :
    ∃ n : ℕ, gapOnlyEscapingSequence n ∉ gapOnlyNormalStrip rho ∧
      |gapOnlyForward (gapOnlyEscapingSequence n)| < eta := by
  have hevent : ∀ᶠ n : ℕ in atTop,
      dist (gapOnlyForward (gapOnlyEscapingSequence n)) 0 < eta :=
    Metric.tendsto_nhds.mp tendsto_gapOnlyForward_escapingSequence_zero eta heta
  obtain ⟨n, hn⟩ := eventually_atTop.1 hevent
  refine ⟨n, gapOnlyEscapingSequence_not_mem_gapOnlyNormalStrip hrho n, ?_⟩
  simpa [Real.dist_eq] using hn n le_rfl

/-- A local zero-fibre description cannot entail a positive residual barrier
on the physical complement. This is the P2-G0 near-level nonescape gate. -/
theorem no_positive_residual_gap_outside_gapOnlyHalfNormalStrip :
    ¬ ∃ delta : ℝ, 0 < delta ∧ ∀ p : ℝ × ℝ,
      p ∉ gapOnlyHalfNormalStrip → delta ≤ |gapOnlyForward p| := by
  rintro ⟨delta, hdelta, hgap⟩
  obtain ⟨n, hnoutside, hnsmall⟩ :=
    exists_gapOnly_near_level_outside_halfNormalStrip hdelta
  exact (not_lt_of_ge (hgap (gapOnlyEscapingSequence n) hnoutside)) hnsmall

/-- No positive residual barrier exists outside any fixed normal strip of
width at most one.  This is the radius-uniform form of the P2-G0 obstruction. -/
theorem no_positive_residual_gap_outside_gapOnlyNormalStrip {rho : ℝ}
    (hrho : rho ≤ 1) :
    ¬ ∃ delta : ℝ, 0 < delta ∧ ∀ p : ℝ × ℝ,
      p ∉ gapOnlyNormalStrip rho → delta ≤ |gapOnlyForward p| := by
  rintro ⟨delta, hdelta, hgap⟩
  obtain ⟨n, hnoutside, hnsmall⟩ :=
    exists_gapOnly_near_level_outside_normalStrip hrho hdelta
  exact (not_lt_of_ge (hgap (gapOnlyEscapingSequence n) hnoutside)) hnsmall

end

end VPSP.P2NearLevelGapCounterexample

#print axioms VPSP.P2NearLevelGapCounterexample.gapOnlyForward_eq_zero_iff_mem_gapOnlyZeroFibre
#print axioms VPSP.P2NearLevelGapCounterexample.hasFDerivAt_gapOnlyForward_on_zeroFibre
#print axioms VPSP.P2NearLevelGapCounterexample.fderiv_gapOnlyForward_on_zeroFibre_surjective
#print axioms VPSP.P2NearLevelGapCounterexample.tendsto_gapOnlyForward_escapingSequence_zero
#print axioms VPSP.P2NearLevelGapCounterexample.no_positive_residual_gap_outside_gapOnlyHalfNormalStrip
#print axioms VPSP.P2NearLevelGapCounterexample.no_positive_residual_gap_outside_gapOnlyNormalStrip
