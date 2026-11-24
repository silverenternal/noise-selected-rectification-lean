# Actual Euclidean tangent slice and the checked fixed-level area formula

Define tau(t)=Xi(toLp(p0.fst,t)) using the actual Euclidean local inverse.
The affine insertion has derivative euclideanProductInr, so the chain rule
identifies Dtau with actualTangentMap. Derive a positive tangent ball where
the Euclidean inverse agrees with the raw inverse chart and is C1, using
owned Euclidean regularity and canonicalTargetToAmbient internally.
On this open ball tau equals the previously constructed inverseTangentSlice;
local equality then identifies the derivatives and metric Jacobians.

Intersect this radius with the already checked N1 radius from
P2FixedChartAreaFormula.exists_owned_inverseTangentSlice_area_formula and
shrink to a positive closed ball. Transfer the literal image and integrand
through pointwise equality for every measurable subcell. No area equality,
caller-selected chart or tangent Jacobian identity is supplied as a premise.
Focused Lean, standard-axiom output, and explicit evidence are required.
