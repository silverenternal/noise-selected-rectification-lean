# R4 moving algebraic-kernel integrability semantic audit

Date: 2026-09-24

`R4BranchAdaptedAlgebraicKernelIntegrability20260924.lean` imports the exact
literal `h` from the prelude and proves three progressively stronger facts:

| Declaration | Meaning | Scope |
| --- | --- | --- |
| `h_le_gaussian_on_tail` | explicit tail majorant beyond `|l|+1` | `m,n>0` |
| `integrableOn_h_outside` | finite outside-tail mass | `m,n>0` |
| `integrable_h` | `Integrable (h m n l) volume` | `m,n>0` |

The proof does not replace the moving algebraic kernel with the older
fixed-scale nearest-Gaussian envelope.  It uses that Gaussian only as an
explicit pointwise majorant on the verified exterior set.  The compact part
is retained as the literal continuous kernel.

No positivity of the integral, change of variables under reflection, uniform
in-`l` bound, contact-moment estimate, normalized law, or total-variation
claim is present.  The theorem therefore discharges exactly the first typed
finiteness premise identified by the display-(13) audit.
