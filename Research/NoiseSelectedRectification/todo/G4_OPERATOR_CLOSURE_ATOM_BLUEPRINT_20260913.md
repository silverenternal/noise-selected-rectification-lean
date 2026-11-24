# G4 operator closure atom blueprint (2026-09-13)

## Scope
Prove a purely algebraic semigroup composition law for the candidate Hermite-Hodge mode amplitude. This is a supporting operator-closure atom and does not assert global OU law, posterior velocity closure, PDE identification, or the NSR-S endpoint.

## Target
For `n : ℕ` and `τ σ : ℝ`,
`modeAmplitude n (τ + σ) = modeAmplitude n τ * modeAmplitude n σ`.

## Verification
Compile the dedicated Lean file with `lake env lean`; inspect `#print axioms`. Register as supporting evidence only; G4 remains blocked.
