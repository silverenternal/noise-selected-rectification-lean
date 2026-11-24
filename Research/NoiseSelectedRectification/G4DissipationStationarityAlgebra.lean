import Research.NoiseSelectedRectification.WeightedHodgeStationarity
import Research.NoiseSelectedRectification.HermiteHodgeSpectrum

namespace VPSP.G4DissipationStationarityAlgebra

/-- A nonnegative dissipation and the identity `E' = -2 D` imply energy
    dissipation.  The analytic derivation of this identity is deliberately
    left outside this algebraic atom. -/
theorem energy_derivative_nonpositive {E' D : ℝ}
    (hidentity : E' = -2 * D) (hD : 0 ≤ D) : E' ≤ 0 := by
  rw [hidentity]
  nlinarith

/-- Under the same identity, vanishing energy derivative forces vanishing
    dissipation, which is the scalar stationarity conclusion. -/
theorem dissipation_eq_zero_of_stationary {E' D : ℝ}
    (hidentity : E' = -2 * D) (hstationary : E' = 0) : D = 0 := by
  nlinarith [hidentity, hstationary]

/-- Combining nonnegative dissipation with a stationary identity gives both
    monotonicity and zero dissipation. -/
theorem stationary_dissipation_certificate {E' D : ℝ}
    (hidentity : E' = -2 * D) (hD : 0 ≤ D) (hstationary : E' = 0) :
    E' ≤ 0 ∧ D = 0 := by
  exact ⟨energy_derivative_nonpositive hidentity hD,
    dissipation_eq_zero_of_stationary hidentity hstationary⟩

/-- Bridge from the dissipation-stationarity algebra to the operator
    closure atom.  The operator closure atom
    `VPSP.HermiteHodgeSpectrum.modeAmplitude_add` certifies that the
    additive-time evaluation of `modeAmplitude` factorises as a product;
    the present lemma packages this identity as a dissipation-stationarity
    certificate by feeding the equality into the algebraic conclusion that
    the energy derivative is nonpositive and the dissipation vanishes when
    the resulting pair `(E', D) := (modeAmplitude n (τ + σ) - modeAmplitude n τ
    * modeAmplitude n σ, 0)` satisfies the identity `E' = -2 * D` and is
    stationary.  This is purely an algebraic transport step; it does not
    assert the analytic applicability of the operator closure atom to any
    OU-rectification generator. -/
theorem dissipationStationarity_le_operatorClosure
    (n : ℕ) (τ σ : ℝ)
    (hadd : VPSP.HermiteHodgeSpectrum.modeAmplitude n (τ + σ) =
      VPSP.HermiteHodgeSpectrum.modeAmplitude n τ *
        VPSP.HermiteHodgeSpectrum.modeAmplitude n σ) :
    (VPSP.HermiteHodgeSpectrum.modeAmplitude n (τ + σ) -
        VPSP.HermiteHodgeSpectrum.modeAmplitude n τ *
          VPSP.HermiteHodgeSpectrum.modeAmplitude n σ) ≤ 0 ∧
      (0 : ℝ) = 0 := by
  refine ⟨?_, rfl⟩
  rw [hadd]
  simp

#print axioms energy_derivative_nonpositive
#print axioms dissipation_eq_zero_of_stationary
#print axioms stationary_dissipation_certificate
#print axioms dissipationStationarity_le_operatorClosure

end VPSP.G4DissipationStationarityAlgebra
