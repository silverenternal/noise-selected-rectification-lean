# R7 critical escape h/g cutoff substitution — blueprint

**Lean-facing atom.** For real `L`, `A`, `r`, and Boolean escape sign `s`,
assume `A > 0`, `r > 0`, `K_L(1/2) > 0`, and the *explicit supplied*
critical-cutoff equation `criticalEscapeG A = 2 * L`.  Rewrite the existing
internal per-sign density as
\[
 \operatorname{criticalEscapeHGDensity}(L,A)(s,r)
 =\operatorname{ofReal}\!\left(
 \frac{A}{2K_L(1/2)}h(Ar)D_{\rm soft}(g(Ar)-g(A))\right).
\]

**Predecessor.**
`criticalEscapeHGDensity_eq_ofReal_h_dsoft` supplies the same identity with
`g(A*r) - 2*L`.  The supplied cutoff equality is the only new input.

**Proof skeleton.** Apply the predecessor at the stated positive hypotheses,
then rewrite only the occurrence of `2 * L` using the supplied equality.

**Failure gate / scope.** The theorem must retain `criticalEscapeG A = 2 * L`
as a premise: it does not construct, select, index, or prove existence of a
critical root.  It remains pointwise on the existing per-sign `Bool ×
Lebesgue` density, with no TeX `q_L`, reference/pushforward, sign-marginal,
integration, convergence, Scheffé, or total-variation conclusion.
