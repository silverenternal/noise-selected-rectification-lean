import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Order.Field

/-!
# A clean noncompact fibre with escaped near-level mass

Local normal charts and coarea cannot by themselves yield a positive residual
gap outside a fixed tube.  This module records the concrete obstruction used
by the P1 theorem boundary:

`F(x,y) = exp (-x^2) * y` has the single noncompact zero fibre `y = 0`, but
the points `(n, 1)` remain outside a fixed normal strip while their residuals
tend to zero.  Hence a global complement estimate must use genuine weighted
geometry; it cannot be inferred from clean local fibre structure alone.
-/

namespace VPSP.P1EscapedNearLevelObstruction

open Filter Topology Set

noncomputable section

/-- A smooth scalar forward map with a nonproper near-level geometry. -/
def escapedForward (p : ℝ × ℝ) : ℝ :=
  Real.exp (-(p.1 ^ 2)) * p.2

/-- Its exact zero fibre. -/
def escapedZeroFibre : Set (ℝ × ℝ) := {p | p.2 = 0}

/-- A fixed normal strip around that fibre. -/
def escapedHalfNormalStrip : Set (ℝ × ℝ) := {p | |p.2| < (1 / 2 : ℝ)}

/-- Escaping ambient points at fixed vertical displacement one. -/
def escapedSequence (n : ℕ) : ℝ × ℝ := ((n : ℝ), 1)

/-- The zero fibre is exactly the horizontal line, with no extra remote
component hidden by the decaying coefficient. -/
theorem escapedForward_eq_zero_iff_mem_escapedZeroFibre (p : ℝ × ℝ) :
    escapedForward p = 0 ↔ p ∈ escapedZeroFibre := by
  change Real.exp (-(p.1 ^ 2)) * p.2 = 0 ↔ p.2 = 0
  constructor
  · intro h
    rcases mul_eq_zero.mp h with hzero | hzero
    · exact False.elim ((Real.exp_ne_zero _) hzero)
    · exact hzero
  · intro hzero
    simp [hzero]

/-- The zero fibre is regular at every one of its points: the vertical
direction is an explicit right-inverse direction for the derivative.  This
certifies that the escaped-near-level obstruction is not caused by a critical
point on the fibre. -/
theorem hasFDerivAt_escapedForward_on_escapedZeroFibre (a : ℝ) :
    HasFDerivAt escapedForward
      (Real.exp (-(a ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (a, 0) := by
  let z : ℝ × ℝ := (a, 0)
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd
  have hnegSquare : HasFDerivAt (fun p : ℝ × ℝ => -(p.1 ^ 2))
      (-((2 : ℝ) * a) • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    convert (hfst.pow 2).neg using 1 <;> try rfl
    apply ContinuousLinearMap.ext
    intro w
    simp [z]
  have hexp : HasFDerivAt (fun p : ℝ × ℝ => Real.exp (-(p.1 ^ 2)))
      (Real.exp (-(a ^ 2)) • (-((2 : ℝ) * a) • ContinuousLinearMap.fst ℝ ℝ ℝ)) z := by
    convert (Real.hasDerivAt_exp (-(a ^ 2))).comp_hasFDerivAt z hnegSquare using 1 <;> try rfl
  have hproduct := hexp.mul hsnd
  unfold escapedForward
  change HasFDerivAt (fun p : ℝ × ℝ => Real.exp (-(p.1 ^ 2)) * p.2)
    (Real.exp (-(a ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (a, 0)
  convert hproduct using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro w
  simp [z]

/-- The displayed derivative is the actual Fréchet derivative, not merely a
candidate linearization. -/
theorem fderiv_escapedForward_on_escapedZeroFibre (a : ℝ) :
    fderiv ℝ escapedForward (a, 0) =
      Real.exp (-(a ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
  (hasFDerivAt_escapedForward_on_escapedZeroFibre a).fderiv

/-- Every point of the noncompact zero fibre is regular.  Thus the failure of
a fixed outside-tube residual gap below is a genuine nonproper clean-fibre
phenomenon rather than a critical-value artifact. -/
theorem fderiv_escapedForward_on_escapedZeroFibre_surjective (a : ℝ) :
    Function.Surjective (fderiv ℝ escapedForward (a, 0)) := by
  rw [fderiv_escapedForward_on_escapedZeroFibre]
  intro b
  let c : ℝ := Real.exp (-(a ^ 2))
  refine ⟨(0, b / c), ?_⟩
  change c * (b / c) = b
  exact mul_div_cancel₀ b (Real.exp_ne_zero _)

/-- Along the escaping sequence the residual is exactly a Gaussian tail. -/
theorem escapedForward_escapedSequence (n : ℕ) :
    escapedForward (escapedSequence n) = Real.exp (-((n : ℝ) ^ 2)) := by
  simp [escapedForward, escapedSequence]

/-- The escaping residual tends to zero although its normal displacement is
fixed. -/
theorem tendsto_escapedForward_escapedSequence_zero :
    Tendsto (fun n : ℕ => escapedForward (escapedSequence n)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun x : ℝ => -(x ^ 2)) atTop atBot := by
    exact tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
  have harg : Tendsto (fun n : ℕ => -((n : ℝ) ^ 2)) atTop atBot :=
    hsq.comp tendsto_natCast_atTop_atTop
  simpa [escapedForward_escapedSequence, Function.comp_def] using Real.tendsto_exp_atBot.comp harg

/-- Every escaping point remains outside the fixed half-width normal strip. -/
theorem escapedSequence_not_mem_escapedHalfNormalStrip (n : ℕ) :
    escapedSequence n ∉ escapedHalfNormalStrip := by
  norm_num [escapedSequence, escapedHalfNormalStrip]

/-- There are arbitrarily small forward residuals outside the fixed normal
strip.  This is the quantitative obstruction to an inferred complement gap. -/
theorem exists_escaped_near_level_outside_halfNormalStrip {eta : ℝ} (heta : 0 < eta) :
    ∃ n : ℕ, escapedSequence n ∉ escapedHalfNormalStrip ∧
      |escapedForward (escapedSequence n)| < eta := by
  have hevent : ∀ᶠ n : ℕ in atTop, dist (escapedForward (escapedSequence n)) 0 < eta :=
    Metric.tendsto_nhds.mp tendsto_escapedForward_escapedSequence_zero eta heta
  obtain ⟨n, hn⟩ := eventually_atTop.1 hevent
  refine ⟨n, escapedSequence_not_mem_escapedHalfNormalStrip n, ?_⟩
  simpa [Real.dist_eq] using hn n le_rfl

/-- No positive residual barrier can be deduced outside this fixed strip.
The conclusion is stated directly against the real forward residual, not a
formal complement-mass field. -/
theorem no_positive_residual_gap_outside_escapedHalfNormalStrip :
    ¬ ∃ delta : ℝ, 0 < delta ∧ ∀ p : ℝ × ℝ,
      p ∉ escapedHalfNormalStrip → delta ≤ |escapedForward p| := by
  rintro ⟨delta, hdelta, hgap⟩
  obtain ⟨n, hnoutside, hnsmall⟩ :=
    exists_escaped_near_level_outside_halfNormalStrip hdelta
  exact (not_lt_of_ge (hgap (escapedSequence n) hnoutside)) hnsmall

end

end VPSP.P1EscapedNearLevelObstruction

#print axioms VPSP.P1EscapedNearLevelObstruction.escapedForward_eq_zero_iff_mem_escapedZeroFibre
#print axioms VPSP.P1EscapedNearLevelObstruction.hasFDerivAt_escapedForward_on_escapedZeroFibre
#print axioms VPSP.P1EscapedNearLevelObstruction.fderiv_escapedForward_on_escapedZeroFibre
#print axioms VPSP.P1EscapedNearLevelObstruction.fderiv_escapedForward_on_escapedZeroFibre_surjective
#print axioms VPSP.P1EscapedNearLevelObstruction.tendsto_escapedForward_escapedSequence_zero
#print axioms VPSP.P1EscapedNearLevelObstruction.exists_escaped_near_level_outside_halfNormalStrip
#print axioms VPSP.P1EscapedNearLevelObstruction.no_positive_residual_gap_outside_escapedHalfNormalStrip
