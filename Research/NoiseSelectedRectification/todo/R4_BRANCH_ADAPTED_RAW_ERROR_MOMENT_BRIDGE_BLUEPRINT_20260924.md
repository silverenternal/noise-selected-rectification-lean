# R4 branch-adapted raw-error moment bridge — blueprint

## Lean-facing statement

For the literal kernel `h m n L`, let `f(y)=ρ(δy)h(y)` and `g(y)=q(y)h(y)`.
Under integrability of `f`, `g`, and `d_L^αh`, a nonnegative coefficient
`Aδ^α`, the pointwise Hölder-error-style bound
`|ρ(δy)-q(y)|≤Aδ^αd_L(y)^α`, and the already verified display-(13)-form
moment bound `∫d_L^αh≤C H`, prove
`∫|f-g|≤Aδ^α C H`.

## Predecessors

* `R4AllSeparationUniformRatio20260924` for the literal moment bound;
* future branch-weight Hölder atom for the pointwise hypothesis;
* future branch-weight integrability atom for `f` and `g`.

## Proof skeleton

Factor the raw-density difference pointwise as `(ρ(δy)-q(y))*h(y)`. Use
`h≥0` and the pointwise bound, integrate against the supplied integrable
weighted kernel, then multiply the display-(13) bound by the proved
nonnegative coefficient.

## Falsification gate

Do not apply this bridge if `q` is not the same branch weight as in the
pointwise error, if its kernel differs from `h`, or if `f/g` integrability is
not separately supplied. This theorem supplies neither a denominator floor
nor a normalized/TV conclusion.
