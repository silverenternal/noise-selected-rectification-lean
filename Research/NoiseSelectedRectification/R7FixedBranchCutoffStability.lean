import Research.NoiseSelectedRectification.R7AffineBranchFixedMatrixPhaseBridge

/-!
# Quantitative cutoff stability for a fixed two-branch phase law

This module isolates the algebraic analytic step needed after a cutoff
calculation: if each of two positive fixed branch masses is perturbed by at
most `δ`, then the normalized positive-branch probability changes by at most
`δ / (aPlus + aMinus - 2 δ)`.  It supplies a finite-cutoff remainder-to-TV
atom, but does not prove that a concrete polynomial-phase cutoff has such
remainders.
-/

namespace VPSP.R7FixedBranchCutoffStability

open VPSP.R7BranchFixedMatrixPolynomialPhaseLeanAtoms

noncomputable section

/-- Normalized positive mass after finite-cutoff remainders on both branches. -/
def cutoffPositiveSignMass (aPlus aMinus rPlus rMinus : ℝ) : ℝ :=
  (aPlus + rPlus) / (aPlus + aMinus + rPlus + rMinus)

/-- A simultaneous absolute remainder bound keeps the cutoff denominator
strictly positive once the total exact mass dominates twice the error. -/
theorem cutoff_denominator_pos {aPlus aMinus rPlus rMinus δ : ℝ}
    (hrPlus : |rPlus| ≤ δ) (hrMinus : |rMinus| ≤ δ)
    (hgap : 2 * δ < aPlus + aMinus) :
    0 < aPlus + aMinus + rPlus + rMinus := by
  have hp : -δ ≤ rPlus := by linarith [neg_le_of_abs_le hrPlus]
  have hm : -δ ≤ rMinus := by linarith [neg_le_of_abs_le hrMinus]
  nlinarith

/-- Exact numerator identity for the normalized positive-branch cutoff error. -/
theorem cutoff_positive_error_identity {aPlus aMinus rPlus rMinus : ℝ}
    (hden : aPlus + aMinus + rPlus + rMinus ≠ 0)
    (hbase : aPlus + aMinus ≠ 0) :
    cutoffPositiveSignMass aPlus aMinus rPlus rMinus -
        positiveSignMass aPlus aMinus =
      (aMinus * rPlus - aPlus * rMinus) /
        ((aPlus + aMinus) * (aPlus + aMinus + rPlus + rMinus)) := by
  unfold cutoffPositiveSignMass positiveSignMass
  field_simp
  ring

/-- Quantitative two-branch cutoff stability.  This is equivalently a total
variation bound for the Bernoulli sign laws, since their TV distance is the
absolute difference of their positive masses. -/
theorem abs_cutoffPositiveSignMass_sub_positiveSignMass_le {aPlus aMinus rPlus rMinus δ : ℝ}
    (hPlus : 0 < aPlus) (hMinus : 0 < aMinus) (hδ : 0 ≤ δ)
    (hrPlus : |rPlus| ≤ δ) (hrMinus : |rMinus| ≤ δ)
    (hgap : 2 * δ < aPlus + aMinus) :
    |cutoffPositiveSignMass aPlus aMinus rPlus rMinus -
        positiveSignMass aPlus aMinus| ≤ δ / (aPlus + aMinus - 2 * δ) := by
  have hbase : 0 < aPlus + aMinus := add_pos hPlus hMinus
  have htail : 0 < aPlus + aMinus - 2 * δ := by linarith
  have hden : 0 < aPlus + aMinus + rPlus + rMinus :=
    cutoff_denominator_pos hrPlus hrMinus hgap
  rw [cutoff_positive_error_identity hden.ne' hbase.ne']
  rw [abs_div]
  have hnum : |aMinus * rPlus - aPlus * rMinus| ≤
      (aPlus + aMinus) * δ := by
    calc
      |aMinus * rPlus - aPlus * rMinus| ≤
          |aMinus * rPlus| + |aPlus * rMinus| := by
        simpa using (abs_sub_le (aMinus * rPlus) 0 (aPlus * rMinus))
      _ = aMinus * |rPlus| + aPlus * |rMinus| := by
        rw [abs_mul, abs_mul, abs_of_pos hMinus, abs_of_pos hPlus]
      _ ≤ aMinus * δ + aPlus * δ := by
        gcongr
      _ = (aPlus + aMinus) * δ := by ring
  have hprod : 0 < (aPlus + aMinus) *
      (aPlus + aMinus + rPlus + rMinus) := mul_pos hbase hden
  have hlower : (aPlus + aMinus) * (aPlus + aMinus - 2 * δ) ≤
      (aPlus + aMinus) * (aPlus + aMinus + rPlus + rMinus) := by
    have hp : -δ ≤ rPlus := neg_le_of_abs_le hrPlus
    have hm : -δ ≤ rMinus := neg_le_of_abs_le hrMinus
    nlinarith
  have htarget : |aMinus * rPlus - aPlus * rMinus| /
      ((aPlus + aMinus) * (aPlus + aMinus + rPlus + rMinus)) ≤
      δ / (aPlus + aMinus - 2 * δ) := by
    apply (div_le_div_iff₀ hprod htail).2
    nlinarith [hnum, hlower]
  simpa [abs_of_pos hprod] using htarget

/-- Convergence of branchwise cutoff remainders implies convergence of the
normalized sign mass, provided the exact two-branch masses stay fixed. -/
theorem tendsto_cutoffPositiveSignMass_of_tendsto_remainders_zero
    {aPlus aMinus : ℝ} (hPlus : 0 < aPlus) (hMinus : 0 < aMinus)
    (rPlus rMinus : ℕ → ℝ)
    (hrPlus : Filter.Tendsto rPlus Filter.atTop (nhds 0))
    (hrMinus : Filter.Tendsto rMinus Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun N => cutoffPositiveSignMass aPlus aMinus (rPlus N) (rMinus N))
      Filter.atTop (nhds (positiveSignMass aPlus aMinus)) := by
  have hbase : aPlus + aMinus ≠ 0 := (add_pos hPlus hMinus).ne'
  have hden : Filter.Tendsto
      (fun N => aPlus + aMinus + rPlus N + rMinus N) Filter.atTop
      (nhds (aPlus + aMinus)) := by
    have hleft : Filter.Tendsto (fun N => (aPlus + aMinus) + rPlus N)
        Filter.atTop (nhds (aPlus + aMinus)) := by
      simpa using tendsto_const_nhds.add hrPlus
    simpa [add_assoc] using hleft.add hrMinus
  have hnum : Filter.Tendsto (fun N => aPlus + rPlus N) Filter.atTop
      (nhds aPlus) := by
    simpa using tendsto_const_nhds.add hrPlus
  unfold cutoffPositiveSignMass
  change Filter.Tendsto
    ((fun N => aPlus + rPlus N) / (fun N => aPlus + aMinus + rPlus N + rMinus N))
    Filter.atTop (nhds (aPlus / (aPlus + aMinus)))
  exact hnum.div hden hbase

end

end VPSP.R7FixedBranchCutoffStability

#print axioms VPSP.R7FixedBranchCutoffStability.abs_cutoffPositiveSignMass_sub_positiveSignMass_le
#print axioms VPSP.R7FixedBranchCutoffStability.tendsto_cutoffPositiveSignMass_of_tendsto_remainders_zero
