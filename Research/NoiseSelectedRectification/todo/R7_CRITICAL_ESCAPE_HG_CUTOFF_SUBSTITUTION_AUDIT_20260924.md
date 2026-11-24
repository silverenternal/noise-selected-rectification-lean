# R7 critical escape h/g cutoff substitution — semantic audit

`R7CriticalEscapeHGCutoffSubstitution20260924` proves one pointwise equality
for the existing `criticalEscapeHGDensity` on `(s,r) : EscapeSign × ℝ`.  The
Boolean sign remains an arbitrary coordinate; consequently any later measure
statement must retain the established `Bool × Lebesgue` reference and may not
silently turn this into an unsigned density.

The proof consumes all of `A > 0`, `r > 0`, and `K_L(1/2) > 0` through the
predecessor.  Its only additional premise is literally
`criticalEscapeG A = 2 * L`; it rewrites the cutoff term and nothing else.
Thus it neither proves existence, positivity, uniqueness, source alignment,
or discrete indexing of a critical root/cutoff.

The right side is still an internal `ENNReal.ofReal` expression.  No theorem
identifies it with TeX equation (17) or `q_L`; no physical/full-posterior
pushforward, escape-reference change, sign marginalization, integral,
asymptotic, conventional total-variation, or Scheffé assertion is made.
