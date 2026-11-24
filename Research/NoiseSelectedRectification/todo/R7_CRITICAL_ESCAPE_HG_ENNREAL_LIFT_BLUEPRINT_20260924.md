# R7 critical escape h/g ENNReal lift — blueprint

**Lean-facing atom.** For real `L`, `A`, a Boolean escape sign `s`, and
`r > 0`, assume `A > 0` and `K_L(1/2) > 0`.  Establish the pointwise identity
on the existing positive carrier:
\[
 \operatorname{criticalEscapeHGDensity}(L,A)(s,r)
 =\operatorname{ofReal}\!\left(
 \frac{A}{2K_L(1/2)}h(Ar)D_{\rm soft}(g(Ar)-2L)\right).
\]
The left side retains its existing `EscapeSign × ℝ` domain and is interpreted
only with its already-defined `Bool × Lebesgue` reference.

**Predecessor.**
`criticalEscapeHGRealFactor_eq_h_dsoft` supplies the real four-factor
cancellation at `u = A*r`.

**Proof skeleton.** Prove positivity of the Jacobian, normalizer, Gaussian,
and soft-cutoff factors. Rewrite the exact factorwise `ENNReal.ofReal`
product using `ENNReal.ofReal_mul`; rewrite the positive normalizer inverse
using `ENNReal.ofReal_inv_of_pos`; then apply the real cancellation.

**Boundary.** This is no TeX `q_L` identification, root/cutoff alignment,
pushforward/reference equality, integral, convergence, Scheffé, or total
variation statement. It requires both positive `A` and the exact positive
normalizer hypothesis.
