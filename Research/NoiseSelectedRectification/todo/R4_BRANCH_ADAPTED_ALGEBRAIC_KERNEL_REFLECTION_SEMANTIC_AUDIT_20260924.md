# R4 moving algebraic-kernel reflection semantic audit

`h_neg_measurePreserving` is the actual Lebesgue transport for scalar
negation. `integrable_h_reflect_comp` composes it with positive-order
`integrable_h`. `integral_h_reflect` then applies the transport to the
literal `h m n (-l)` and rewrites pointwise using the prelude identity.

The integral equality is valid syntactically for all natural orders because
Lean's integral is total; finiteness is deliberately kept in the separate
positive-order theorem. Thus this module does not conceal the zero-order
nonintegrability obstruction.
