import Research.NoiseSelectedRectification.R7BranchFixedMatrixPolynomialPhaseLeanAtoms

/-!
# Exact two-sided sign-ratio perturbation identity (R7)

This is the algebraic interface needed when the two escaped branch masses are
known only up to additive cutoff errors.  It isolates the numerator
`e₊ B - A e₋`; positivity of the two denominators is kept explicit.  No
asymptotic, Gaussian, or NSR-S assertion is made here.
-/

namespace VPSP.R7EscapeSignRatioPerturbationIdentity20260919

open VPSP.R7BranchFixedMatrixPolynomialPhaseLeanAtoms

noncomputable section

/-- Exact difference between a perturbed and unperturbed positive branch
ratio.  The hypotheses expose precisely the two nonzero denominators needed
for cancellation, so this lemma can be instantiated with finite-cutoff
errors without hidden division-by-zero assumptions. -/
theorem positiveSignMass_perturbation_identity
    {A B ePlus eMinus : ℝ}
    (hbase : 0 < A + B)
    (hpert : 0 < A + B + ePlus + eMinus) :
    (A + ePlus) / (A + B + ePlus + eMinus) - A / (A + B)
      = (ePlus * B - A * eMinus) /
          ((A + B + ePlus + eMinus) * (A + B)) := by
  have hbase_ne : A + B ≠ 0 := ne_of_gt hbase
  have hpert_ne : A + B + ePlus + eMinus ≠ 0 := ne_of_gt hpert
  field_simp [hbase_ne, hpert_ne]
  ring

/-- The same identity in the project sign-mass notation. -/
theorem positiveSignMass_perturbation_identity_named
    {A B ePlus eMinus : ℝ}
    (hbase : 0 < A + B)
    (hpert : 0 < A + B + ePlus + eMinus) :
    positiveSignMass (A + ePlus) (B + eMinus) - positiveSignMass A B
      = (ePlus * B - A * eMinus) /
          ((A + B + ePlus + eMinus) * (A + B)) := by
  simpa [positiveSignMass, add_assoc, add_left_comm, add_comm] using
    (positiveSignMass_perturbation_identity (A := A) (B := B)
      (ePlus := ePlus) (eMinus := eMinus) hbase hpert)

end
end VPSP.R7EscapeSignRatioPerturbationIdentity20260919

#print axioms VPSP.R7EscapeSignRatioPerturbationIdentity20260919.positiveSignMass_perturbation_identity
#print axioms VPSP.R7EscapeSignRatioPerturbationIdentity20260919.positiveSignMass_perturbation_identity_named
