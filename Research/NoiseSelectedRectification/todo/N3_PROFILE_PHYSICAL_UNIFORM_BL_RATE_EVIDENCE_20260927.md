# Genuine periodic-profile posterior: uniform BL rate

## Verified theorem

`N3ProfilePhysicalUniformBLRate20260927.lean` proves a uniform bound for the
actual Gaussian-prior full-plane posterior of every
`PeriodicSimpleRootProfile`. For some profile-dependent `ε₀>0`, every
`0<ε<ε₀` and every unit bounded-Lipschitz test `f` satisfy

\[
\left|\mathbb E_{\Pi_\varepsilon}f-
\int_{\mathbb R}p_{\rm sh}(s)f(s,0)\,ds\right|
\le K_g\varepsilon,
\]

where `p_sh = profileSheetProbabilityDensity`, `L` is the positive sheet
evidence coefficient, `A` is the positive sum of physical root coefficients,
`C₀` is the standard two-dimensional Gaussian prior constant, and

\[
Q=\int_{\mathbb R^2}\texttt{sheetQuotientMajorant},\quad
C_N=2C_0 Q+A+2,\quad C_E=A+1,\quad
K_g=\frac{2(C_N+C_E)}{L}>0.
\]

All constants depend only on the profile, never on `f`. The proof does not
apply the fixed-test posterior first-variation theorem to a supremum.
Instead, unit BL gives the pointwise normal estimate
`|f(s,εu)-f(s,0)|≤ε|u|`, and `weightedSheetQuotient_integral_uniform_bound`
gives an integrated bound of `2Q` for every test. The literal physical root
union and cemetery masses are eventually bounded by `(A+1)ε²` and `ε²`;
the full evidence has error at most `(A+1)ε²` and is at least `Lε/2`.
The normalization estimate yields the displayed uniform constant.

`N3ProfilePhysicalSharpBLWitness20260927.lean` supplies the matching
positive linear lower bound with the explicit unit-BL test
`f(s,h)=arctan(h)/2`:

\[
\frac{\mathbb E_{\Pi_\varepsilon}f}{\varepsilon}
\longrightarrow \frac{\pi A}{8L}>0.
\]

The same Lean file now defines `physicalUnitBLDistance` as the supremum of
all these *actual* unit-BL test discrepancies and proves
`physicalUnitBLDistance_eventual_theta_linear`:

\[
\frac{\pi A}{16L}\,\varepsilon
\le d_{\rm BL}(\Pi_\varepsilon,\Pi_{\rm sh})
\le K_g\varepsilon
\quad\text{for all sufficiently small positive }\varepsilon.
\]

Thus the dual BL distance has order `Θ(ε)` in Lean. Its exact leading
constant is not asserted. No `W₁` upper bound is asserted; that would
require a separate unbounded-test moment and transport estimate.

## Validation

From the repository root:

```text
lake env lean Research/NoiseSelectedRectification/N3ProfilePhysicalUniformBLRate20260927.lean
```

Focused compilation exits 0. Both main upper-bound theorems and the direct
`physicalUnitBLDistance_eventual_theta_linear` theorem print only
`propext`, `Classical.choice`, and `Quot.sound`; the new file contains no
`sorry`, `admit`, or new `axiom`. The earlier sharp-witness file was likewise
focused-compiled with the same trust audit.
The registered complete `lake build` passed 10,459 jobs and the
trusted-boundary check passed. The 15-page manuscript now states the exact
dual BL order with the same unit-test definition and no `W₁` claim.
