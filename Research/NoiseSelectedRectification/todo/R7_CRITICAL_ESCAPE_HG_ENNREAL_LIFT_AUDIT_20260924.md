# R7 critical escape h/g ENNReal lift — semantic audit

`R7CriticalEscapeHGEnnrealLift20260924` proves a pointwise identity for the
already defined internal density `criticalEscapeHGDensity` at a point `(s,r)`
with `r>0`, `A>0`, and an explicit `K_L(1/2)>0` premise.  It preserves the
actual `EscapeSign × ℝ` type of the density; hence any later measure use must
continue to use the existing `Bool × Lebesgue` reference, with no implicit
sign marginalization.

The proof transports only the factorwise finite `ENNReal.ofReal` expression.
Its inverse rewrite is justified by strict positivity of the normalizer, and
the other three factor multiplications by their proved nonnegativity.  Thus it
does not hide an extended-real `top`, zero-inverse, or negative-`ofReal`
conversion.

No theorem identifies this internal expression with manuscript equation (17)
or TeX `q_L`.  There is no root/cutoff relation, physical/full-posterior
pushforward, reference change, integration, limiting assertion, conventional
TV claim, or Scheffé conclusion.  The theorem cannot be used at `r=0`, with
nonpositive `A`, or without the positive-normalizer premise.
