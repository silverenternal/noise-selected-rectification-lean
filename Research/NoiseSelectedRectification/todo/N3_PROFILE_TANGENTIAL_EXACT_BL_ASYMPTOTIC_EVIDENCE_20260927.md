# Actual tangential bounded-Lipschitz distance: exact first-order norm

Date: 2026-09-27. Status: focused Lean proof closed; N3 remains `in_progress`.

`N3ProfileTangentialExactBLAsymptotic20260927.lean` defines the literal
finite-noise tangential dual unit-BL distance from the normalized sheet law,
using the actual whole-plane profile posterior expectation. Its coefficient
is the dual unit-BL norm of the signed first correction

\[
 \phi\longmapsto
 \frac{B_g(\phi)}{L_g}-\frac{A_g N_g(\phi)}{L_g^2},
\]

where `N_g` is the sheet weighted coefficient, `B_g` is the root weighted
coefficient, and `A_g` is the countable root series. The theorem
`tangentialPhysicalBLDistance_scaled_limit` proves

\[
 \lim_{\varepsilon\downarrow0}
 \frac{d_{\mathrm{BL},\mathrm{tan}}(P_{g,\varepsilon},P_{g,0})}
      {\varepsilon}
 =\sup_{\|\phi\|_\infty\le1,\,\operatorname{Lip}(\phi)\le1}
 \left|\frac{B_g(\phi)}{L_g}-
            \frac{A_gN_g(\phi)}{L_g^2}\right|.
\]

The proof uses the already proved **uniform** first variation over one common
unit tangential BL class, explicit coefficient bounds that ensure the supremum
is finite, and elementary supremum inequalities. The class is encoded by
`UnitTangentialBL`: continuity and `IsUnitBoundedLipschitz` of the ambient
pullback `z ↦ φ z.1`. No claim is made for all ambient unit BL tests, all
bounded continuous tests uniformly, or first-order total variation. The
paper's previous exact `Θ(ε)` ambient BL statement is separate; this theorem
is the exact tangential coefficient.

Focused command:

```text
lake env lean Research/NoiseSelectedRectification/N3ProfileTangentialExactBLAsymptotic20260927.lean
```

Exit code 0. The printed theorem axioms are only `propext`,
`Classical.choice`, and `Quot.sound`.
