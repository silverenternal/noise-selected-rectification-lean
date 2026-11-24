# R7 global log-escape COV: atomic blueprint

**Status:** `in_progress`; this document and its Lean atom do not establish a
manuscript-coordinate TV or an `L¹` convergence result.

## Claim being decomposed

For `A > 0`, the physical square coordinate is `t=x²≥0` and the escape
coordinate is `y=log(1+t)/A`.  After the existing normal-coordinate Fubini
step, the required base reference calculation would identify the pushforward
of `Measure.map squareSignMap volume` under `escapeBaseMap A` with a density
relative to `Bool` counting measure times Lebesgue measure.  On each strict
sign branch the candidate density is

\[
  {A e^{Ay}\over2\sqrt{e^{Ay}-1}},\qquad y>0.
\]

## Dependency graph

| Node | Lean artifact | State | Exact content |
|---|---|---|---|
| Normal marginal | `R7EscapeNormalMarginalFubini20260924` | passed | leaves the actual square/sign marginal as a pushforward measure |
| Finite branch CoV | `R7EscapeBranchJacobian20260924` | passed | windowed, separated branch transport and null zero fibre |
| Global coordinate geometry | `R7GlobalLogEscapeCOV20260924` | passed | positive-half-line bijection, inverse derivative, candidate density measurability |
| Global measure CoV | `GlobalEscapeBaseCOV.pushforward_eq` | open | literal unbounded measure equality |
| Posterior density substitution | downstream | blocked by previous node | must multiply the normal marginal through a proved base COV |

## Atomic proof plan for the open node

1. Split the actual square/sign reference into the two strict sign branches
   and the singleton zero fibre.
2. Prove sigma-finite restricted-measure CoV for `t ↦ log(1+t)/A` on `Ioi 0`,
   using inverse `exp(Ay)-1` and absolute derivative `A exp(Ay)`.
3. Combine that with the already certified square Jacobian
   `1/(2 sqrt t)` and transport both discrete branches to `count × volume`.
4. Reassemble only after verifying the zero fibre is null.  The finite-window
   theorem cannot replace Step 2 because both full branch references have
   infinite mass.

## Failure gate

A finite-window equality, local derivative identity, or a theorem conditional
on `GlobalEscapeBaseCOV` is not the global CoV node.  If sigma-finite
unbounded reassembly cannot be formalized, retain this row as `in_progress`
and do not write `escapeReference.withDensity ...` as an actual R7 law.
