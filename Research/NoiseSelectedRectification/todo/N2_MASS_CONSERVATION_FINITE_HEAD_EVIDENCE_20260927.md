# N2/N3 mass-conservation finite-head shortcut — 2026-09-27

## Atomic blueprint and dependency

The Lean-facing abstract atom has a topological parameter space `α`, a
filter `l`, real cell masses `cell : ℕ → α → ℝ`, a real full mass
`full : α → ℝ`, limiting coefficients `charge : ℕ → ℝ`, and `L : ℝ`.
Its three premises are `Tendsto full l (𝓝 L)`, every fixed-cell `Tendsto`
to `charge n`, and `HasSum charge L`; its conclusion is one `Finset.range N`
whose full-minus-head distance is eventually below any positive `δ`.
The predecessor is the finite-head assembly interface in
`N2FiniteHeadCellAssembly20260925`; this theorem supplies its full-side
head estimate by applying finite-sum convergence and `HasSum.tendsto_sum`.
The falsification gate is the moving-index countermodel below. For the
periodic caller the three premises come respectively from P1's full
evidence limit, `N3PeriodicActualSelectedCellLikelihoodLimit20260927`, and
`N3PeriodicSelectedCoefficientAssembly20260927`.

`N2MassConservationFiniteHeadTail20260927.lean` proves an abstract converse
finite-head theorem. If the full mass tends to `L`, every fixed cell tends to
its coefficient, and those coefficients have `HasSum` exactly `L`, then one
finite head eventually approximates the full mass in absolute distance by
any prescribed error. The theorem also supplies the corresponding one-sided
error bound. Its proof is a finite-sum limit plus the exact `HasSum` tail;
no pointwise sign or finite-noise summability premise is hidden.
The same file has a checked falsification gate: `escapingCell n k` places
unit mass at the moving index `n=k`. Every fixed cell tends to zero and the
finite-noise `tsum` is always one, yet no fixed finite head has even a
half-unit eventual error bound. Thus equality between the full limiting
mass and the coefficient `HasSum` is essential; fixed-cell convergence alone
does not suppress index escape.

`N3PeriodicMassConservationHead20260927.lean` instantiates this theorem on
the **original periodic canonical selected cells**, literal Euclidean
Gaussian prior, true full evidence, and exact selected zero-trace coefficient
series. The resulting finite head approximates full evidence after division
by `epsilon`. The proof consumes the independently proved full-evidence
limit, each actual-cell limit, and coefficient `HasSum`; it does not consume
the separately proved selected physical-tail estimate. The result still
assumes `hnonescape` and nonempty zero fibre.

Focused Lean replay passes for both modules. Their printed declarations use
only `propext`, `Classical.choice`, and `Quot.sound`.
Post-registration repository-root `lake build` passes (10,359 jobs),
trusted boundary passes, coverage is 797 cited / 1,709 import-closure Lean
sources with zero missing or uncovered, and second-stage audit checks 237
recursive / 108 evidence paths with zero errors. JSON parsing and
`git diff --check` pass.

This is a shorter **analytic route when the full coefficient has already
been identified**. It does not prove that coefficient for general NSR-S,
does not give an F-side owner-`G_q` physical charge, and does not imply a
generic full-evidence limit. The periodic countable-exchange proof using
the direct physical selected-tail estimate remains a separate valid route.
