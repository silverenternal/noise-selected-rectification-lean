import Research.NoiseSelectedRectification.R7LogTailCriticalRootGrowthAtom

/-!
# Critical scalar log-tail: coarse linear root upper bound

For the literal critical scalar phase, every nonnegative root at a cutoff
`L ≥ 1` lies below the explicit linear scale `8L`.  The proof is elementary:
`log (1+T) ≤ T/2` once `T ≥ 8`, obtained from `1+x ≤ exp x` at `x=T/4`.

This is a fixed pointwise root estimate only.  It states no sharp correction,
integral estimate, normalizer asymptotic, or probabilistic conclusion.
-/

namespace VPSP.R7LogTailCriticalLinearUpperAtom

open VPSP.R7LogTailScalarPhaseRootAtoms

noncomputable section

/-- Elementary logarithmic estimate used on the large-root branch. -/
theorem log_one_add_le_half_of_eight_le {T : ℝ} (hT : 8 ≤ T) :
    Real.log (1 + T) ≤ T / 2 := by
  have hq : 0 ≤ T / 4 := by linarith
  have hexp : 1 + T / 4 ≤ Real.exp (T / 4) := by
    simpa [add_comm] using Real.add_one_le_exp (T / 4)
  have hsquare : (1 + T / 4) ^ 2 ≤ (Real.exp (T / 4)) ^ 2 := by
    exact sq_le_sq₀ (by linarith) (Real.exp_pos _).le |>.mpr hexp
  have hpoly : 1 + T ≤ (1 + T / 4) ^ 2 := by
    nlinarith
  have hexp_half : (Real.exp (T / 4)) ^ 2 = Real.exp (T / 2) := by
    rw [pow_two, ← Real.exp_add]
    congr 1 <;> ring
  apply (Real.log_le_iff_le_exp (by linarith)).mpr
  rw [← hexp_half]
  exact hpoly.trans hsquare

/-- A nonnegative critical root at `L ≥ 1` has the explicit coarse upper bound
`T ≤ 8L`. -/
theorem critical_root_le_eight_mul_L
    {L T : ℝ} (hL : 1 ≤ L) (_hT : 0 ≤ T)
    (hroot : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    T ≤ 8 * L := by
  by_contra hnot
  have hlarge : 8 ≤ T := by
    have hstrict : 8 * L < T := lt_of_not_ge hnot
    nlinarith
  have hlog : Real.log (1 + T) ≤ T / 2 :=
    log_one_add_le_half_of_eight_le hlarge
  have heq := (scalarLogTailPhase_root_iff (d := (1 : ℝ)) (L := L)
    (beta := (1 : ℝ) / 2) (T := T) one_ne_zero).mp hroot
  norm_num at heq
  nlinarith


/-- Sharper elementary logarithmic estimate on the scale needed for `4L`. -/
theorem log_one_add_le_half_of_four_le {T : ℝ} (hT : 4 ≤ T) :
    Real.log (1 + T) ≤ T / 2 := by
  have hq : 1 / 2 ≤ T / 8 := by linarith
  have hq0 : 0 ≤ T / 8 := by linarith
  have hsq : (1 / 2 : ℝ) ^ 2 ≤ (T / 8) ^ 2 := by
    nlinarith [sq_nonneg (T / 8 - 1 / 2)]
  have hcub : (1 / 2 : ℝ) ^ 3 ≤ (T / 8) ^ 3 := by
    calc
      (1 / 2 : ℝ) ^ 3 = (1 / 2 : ℝ) ^ 2 * (1 / 2) := by ring
      _ ≤ (T / 8) ^ 2 * (1 / 2) := by gcongr
      _ ≤ (T / 8) ^ 2 * (T / 8) := by gcongr
      _ = (T / 8) ^ 3 := by ring
  have hbracket : 0 ≤ (T / 8) ^ 3 + 4 * (T / 8) ^ 2 + 6 * (T / 8) - 4 := by
    nlinarith
  have hpoly : 1 + T ≤ (1 + T / 8) ^ 4 := by
    have hfac : (1 + T / 8) ^ 4 - (1 + T) =
        (T / 8) * ((T / 8) ^ 3 + 4 * (T / 8) ^ 2 + 6 * (T / 8) - 4) := by ring
    have hnonneg : 0 ≤ (T / 8) *
        ((T / 8) ^ 3 + 4 * (T / 8) ^ 2 + 6 * (T / 8) - 4) :=
      mul_nonneg hq0 hbracket
    nlinarith [hfac]
  have hexp : 1 + T / 8 ≤ Real.exp (T / 8) := by
    simpa [add_comm] using Real.add_one_le_exp (T / 8)
  have hpow : (1 + T / 8) ^ 4 ≤ (Real.exp (T / 8)) ^ 4 :=
    pow_le_pow_left₀ (by linarith) hexp 4
  have hexp_half : (Real.exp (T / 8)) ^ 4 = Real.exp (T / 2) := by
    rw [← Real.exp_nat_mul]
    congr 1 <;> norm_num <;> ring
  apply (Real.log_le_iff_le_exp (by linarith)).mpr
  rw [← hexp_half]
  exact hpoly.trans hpow

/-- A nonnegative critical root at `L ≥ 1` is in fact bounded by `4L`. -/
theorem critical_root_le_four_mul_L
    {L T : ℝ} (hL : 1 ≤ L) (_hT : 0 ≤ T)
    (hroot : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    T ≤ 4 * L := by
  by_contra hnot
  have hlarge : 4 ≤ T := by
    have hstrict : 4 * L < T := lt_of_not_ge hnot
    nlinarith
  have hlog : Real.log (1 + T) ≤ T / 2 :=
    log_one_add_le_half_of_four_le hlarge
  have heq := (scalarLogTailPhase_root_iff (d := (1 : ℝ)) (L := L)
    (beta := (1 : ℝ) / 2) (T := T) one_ne_zero).mp hroot
  norm_num at heq
  nlinarith

end

end VPSP.R7LogTailCriticalLinearUpperAtom

#print axioms VPSP.R7LogTailCriticalLinearUpperAtom.log_one_add_le_half_of_eight_le
#print axioms VPSP.R7LogTailCriticalLinearUpperAtom.critical_root_le_eight_mul_L
#print axioms VPSP.R7LogTailCriticalLinearUpperAtom.log_one_add_le_half_of_four_le
#print axioms VPSP.R7LogTailCriticalLinearUpperAtom.critical_root_le_four_mul_L
