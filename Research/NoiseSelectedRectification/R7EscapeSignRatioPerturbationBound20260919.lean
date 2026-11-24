import Research.NoiseSelectedRectification.R7EscapeSignRatioPerturbationIdentity20260919

/-!
# Quantitative two-sided sign-ratio perturbation bound (R7)

This is the finite-error companion of the exact perturbation identity.  It
keeps the lower bound for the perturbed denominator explicit, so a later
cutoff estimate can instantiate the result without silently assuming that a
normalizer stays away from zero.
-/

namespace VPSP.R7EscapeSignRatioPerturbationBound20260919

open VPSP.R7BranchFixedMatrixPolynomialPhaseLeanAtoms
open VPSP.R7EscapeSignRatioPerturbationIdentity20260919

noncomputable section

/-/ If the two branch errors are bounded separately, the normalized positive
mass error is bounded by the corresponding cross-error numerator divided by
the product of the base mass and any positive lower bound for the perturbed
mass. -/
theorem abs_positiveSignMass_perturbation_le
    {A B ePlus eMinus EPlus EMinus L : ℝ}
    (hA : 0 < A) (hB : 0 < B)
    (hEPlus : 0 ≤ EPlus) (hEMinus : 0 ≤ EMinus)
    (hePlus : |ePlus| ≤ EPlus) (heMinus : |eMinus| ≤ EMinus)
    (hL : 0 < L)
    (hden : L ≤ A + B + ePlus + eMinus) :
    |positiveSignMass (A + ePlus) (B + eMinus) -
        positiveSignMass A B| ≤
      (B * EPlus + A * EMinus) / ((A + B) * L) := by
  have hbase : 0 < A + B := add_pos hA hB
  have hdenpos : 0 < A + B + ePlus + eMinus := lt_of_lt_of_le hL hden
  have hnum : |ePlus * B - A * eMinus| ≤ B * EPlus + A * EMinus := by
    calc
      |ePlus * B - A * eMinus| ≤ |ePlus * B| + |A * eMinus| := by
        simpa using (abs_sub_le (ePlus * B) 0 (A * eMinus))
      _ = B * |ePlus| + A * |eMinus| := by
        rw [abs_mul, abs_mul, abs_of_pos hB, abs_of_pos hA]
        ring
      _ ≤ B * EPlus + A * EMinus := by
        gcongr
      _ = B * EPlus + A * EMinus := by ring
  have hnum_nonneg : 0 ≤ B * EPlus + A * EMinus := by positivity
  have hbaseprod : 0 < (A + B) * L := mul_pos hbase hL
  have hdenprod : (A + B) * L ≤
      (A + B) * (A + B + ePlus + eMinus) := by
    exact (mul_le_mul_of_nonneg_left hden (le_of_lt hbase))
  simp only [positiveSignMass]
  have hsum : A + ePlus + (B + eMinus) = A + B + ePlus + eMinus := by ring
  rw [hsum]
  change |(A + ePlus) / (A + B + ePlus + eMinus) - A / (A + B)| ≤
    (B * EPlus + A * EMinus) / ((A + B) * L)
  rw [positiveSignMass_perturbation_identity hbase hdenpos]
  rw [abs_div]
  have hquot :
      |ePlus * B - A * eMinus| /
          ((A + B + ePlus + eMinus) * (A + B)) ≤
        (B * EPlus + A * EMinus) / ((A + B) * L) := by
    have hdenprod' : 0 < (A + B + ePlus + eMinus) * (A + B) :=
      mul_pos hdenpos hbase
    have hcross :
        |ePlus * B - A * eMinus| /
            ((A + B + ePlus + eMinus) * (A + B)) ≤
          (B * EPlus + A * EMinus) /
            ((A + B) * L) := by
      apply div_le_div₀ hnum_nonneg hnum hbaseprod ?_
      simpa [mul_comm, mul_left_comm, mul_assoc] using hdenprod
    exact hcross
  rw [abs_mul, abs_of_pos hdenpos, abs_of_pos hbase]
  simpa [mul_comm, mul_left_comm, mul_assoc] using hquot

end
end VPSP.R7EscapeSignRatioPerturbationBound20260919

#print axioms VPSP.R7EscapeSignRatioPerturbationBound20260919.abs_positiveSignMass_perturbation_le
