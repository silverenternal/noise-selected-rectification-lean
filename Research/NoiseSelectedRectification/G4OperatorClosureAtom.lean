import Research.NoiseSelectedRectification.HermiteHodgeSpectrum

namespace VPSP.HermiteHodgeSpectrum

/-- Candidate Hermite-Hodge mode amplitudes compose under additive slow time.
This is an algebraic semigroup atom, not a global OU or posterior theorem. -/
theorem modeAmplitude_add (n : ℕ) (τ σ : ℝ) :
    modeAmplitude n (τ + σ) = modeAmplitude n τ * modeAmplitude n σ := by
  unfold modeAmplitude
  rw [mul_add, Real.exp_add]

#print axioms VPSP.HermiteHodgeSpectrum.modeAmplitude_add

end VPSP.HermiteHodgeSpectrum
