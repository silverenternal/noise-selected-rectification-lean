# Generic physical-allocation two-term theorem: blueprint (2026-09-27)

## Statement and dependency

Let `q : ℕ`, `ε > 0`, and let the actual likelihood-prior integral admit a
measurable, disjoint **physical** partition into one rank-`q` sheet `S`,
countably many rank-`q+1` cells `I_i`, and a cemetery `C`. On a fixed measure
space, suppose the sheet integral is exactly `ε^q ∫ g_ε` for positive `ε`.
Require `g_ε → g₀` through its first difference quotient: `(g_ε-g₀)/ε → b`
pointwise a.e., with one integrable majorant for those quotients. Then its
coefficient is `L = ∫g₀` and its second coefficient is `B = ∫b`. For the
isolated cells, require `mass(I_i)/ε^(q+1) → a_i` pointwise in `i`, bounded
in absolute value by a summable sequence `M_i`, uniformly for sufficiently
small positive `ε`. Require `mass(C)/ε^(q+1) → 0` and the physical partition
identity. The conclusion is

`E(ε) = L ε^q + (B + ∑' a_i) ε^(q+1) + o(ε^(q+1))`.

The sign of `L` or of the full second coefficient requires **additional**
geometric hypotheses. Positivity of each `a_i` alone is insufficient when
`B` can be negative. In the periodic model, sheet symmetry gives `B=0`.

## Atomic proof

1. Dominated convergence for `(g_ε-g₀)/ε` gives convergence of its integral
   to `B`. The exact sheet change of variables then gives the normalized
   sheet remainder limit `B`.
2. Tannery/dominated countable convergence gives convergence of the sum of
   isolated scaled masses to `∑' a_i`; uniform domination also gives
   summability and permits scaling `ε^(q+1)` through `tsum`.
3. Use the **same physical partition** to add sheet, isolated, and cemetery
   contributions. Elementary algebra proves the normalized evidence limit.

The predecessor nodes are sheet chart/change-of-variables with integrable
first variation, isolated local asymptotics and summable domination, and
physical cemetery suppression. This is an abstract assembly theorem, **not**
a claim that generic nonlinear `F` already satisfies those nodes. The existing
periodic explicit atlas should be instantiated separately, and must not be
identified with canonical near-level selected cells without another proof.

## Checked local output

`N2GenericTwoTermPhysicalAllocation20260927.lean` contains the fixed-chart
first-variation DCT, dominated countable-cell interchange, arbitrary-`q`
physical-partition assembly, and the combined chart/series criterion.
`N2PeriodicGenericTwoTermInstance20260927.lean` applies the assembly theorem
to the **actual explicit periodic Plane atlas**, using previously proved
sheet, isolated union, and cemetery estimates. Focused `lake build` passed
for both modules (the instance finished with 8796 jobs), the transitive
trusted boundary checked 19817 VPSP declarations, and `#print axioms`
reports only Lean's standard foundational axioms. This is a proved analytic intermediate theorem and a periodic
instance; the stronger combined chart-level criterion has not yet been
instantiated line by line, and no general nonlinear `F` chart/retraction or
Jacobian hypothesis has been discharged. Its rank `q` is formal, but geometric
normal-form verification for arbitrary rank remains open.

## Failure gates

Without the summable isolated majorant, per-cell limits do not control mass
escaping to `i≈1/ε`: take one moving unit mass at index `⌊1/ε⌋`, so every
fixed-cell limit is zero but the total remains one. Without the cemetery
condition, the cemetery can carry a nonzero second coefficient. Without
first-variation domination, sheet differentiation under the integral can
fail. These three gates will be stated as explicit hypotheses in Lean.
